import ProximityPrize.SubmissionLower.HingeFrame
import ProximityPrize.SubmissionLower.JointReduce
import ProximityPrize.SubmissionLower.CroppedDifference
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Hinge
open Finset Contact
open scoped Classical
variable {a w k p m d c b i s f e j C R P : ℕ}

/-- Outside the removed triangle the additional cap follows from the weight. -/
theorem redundant (hs : s+b≤2*f+1) (h : Tickets.Fits i b c s e j) :
    Tickets.Fits i b c s (min e f) j ∧ j ≤ i+f+min e f ∧
    j ≤ s+f+min e f ∧ 2*j ≤ 2*s+b+f+min e f := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  have hx : j≤3*f+1 := by omega
  have hy : 2*j≤2*s+b+2*f := by omega
  have hz : 2*j≤2*s+b+f+e := by
    by_cases h : b+e≤f
    · omega
    omega
  refine ⟨⟨h₁,?_,h₃,?_,h₅,?_,h₇,?_⟩,?_,?_,?_⟩ <;> omega

theorem saturation (hs : s+b≤2*f+1) (i c e : ℕ) :
    Tickets.pairedGain i b c s e f = Tickets.gain i b c s e := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁⟩ :=
    redundant hs (Tickets.gain_fits i b c s e)
  apply le_antisymm
  · refine le_trans (min_le_left _ _) ?_
    unfold Tickets.gain Tickets.limit
    gcongr <;> exact min_le_left _ _
  · simp only [Tickets.pairedGain,le_min_iff]
    refine ⟨?_,⟨h₉,h₁₀⟩,Nat.le_div_iff_mul_le (by decide : 0<2) |>.mpr (by omega)⟩
    generalize Tickets.gain i b c s e = y at *
    simp only [Tickets.gain,Tickets.limit,le_min_iff]
    exact ⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩,
      (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by omega),
      (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr (by omega)⟩

def face (a w k p m d : ℕ) :=
  ∑ c ∈ range ((w-3*d)/2+1), if c+d≤p then
    ∑ b ∈ range (w-3*d-2*c+1), ∑ i ∈ range (a+1-(b+c+d)),
      Tickets.Joint.fee w k p m i b c d else 0

def bill (a w k p m : ℕ) := ∑ d ∈ range (k+1),face a w k p m d

theorem unrestricted (hd : 3*d≤w) (h : w<2*(p+1)+d) (a k m : ℕ) :
    face a w k p m d = Trim.layerCost a w k m d := by
  let g := fun b c => ∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w k m i b c d
  unfold face Trim.layerCost
  rw [Trim.lines_eq (w-3*d) g]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at hc
  rw [if_pos (show c+d≤p by omega)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun i _ => ?_
  rw [mem_range] at hb
  change Tickets.Joint.fee _ _ _ _ _ _ _ _ = Tickets.fee _ _ _ _ _ _ _
  unfold Tickets.Joint.fee Tickets.Joint.saved Tickets.fee Tickets.saved
  rw [saturation (by omega : w-(b+2*c+3*d)+b ≤ 2*(p-(c+d))+1)]

theorem last_bill (hk : 3*k≤w) (a m : ℕ) :
    bill a w k (w/2) m = cost a w k m := by
  rw [bill,Trim.sum_layers (by omega : k≤w/3)]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  exact unrestricted (by omega) (by omega) _ _ _

theorem face_eq (hw : w=2*C+R+3*d) (ha : w≤a) (k m : ℕ) :
    face a w k (C+d) m d = total a m C R (k-d) d := by
  rw [face,←sum_filter]
  have hf : (range ((w-3*d)/2+1)).filter (fun c => c+d≤C+d) = range (C+1) := by
    ext c
    rw [mem_filter,mem_range,mem_range];omega
  rw [hf,total]
  refine sum_nbij' (fun c => C-c) (fun f => C-f) ?_ ?_ ?_ ?_ ?_
  · intro c _;rw [mem_range];omega
  · intro f _;rw [mem_range];omega
  · intro c hc;rw [mem_range] at hc;omega
  · intro f hf';rw [mem_range] at hf';omega
  · intro c hc
    rw [mem_range] at hc
    rw [slice,show w-3*d-2*c=R+2*(C-c) by omega, show C-(C-c)=c by omega]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    rw [show a+1-(b+c+d)=a-b-c-d+1 by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [active_eq,show C-(C-c)=c by omega]
    unfold Tickets.Joint.fee Tickets.Joint.saved
    rw [show w-(b+2*c+3*d)=R+2*(C-c)-b by omega,
      show C+d-(c+d)=C-c by omega,Nat.sub_add_eq]

end Aster71.Hinge
