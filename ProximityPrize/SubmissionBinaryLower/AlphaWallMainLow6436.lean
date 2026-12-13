import Mathlib.Tactic.IntervalCases
import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {K r w e v i a H G c L X b z : ℤ} {t : Window6436}

theorem Point6435.main6436_low (q : Point6435 K r w e v i a H G c L X)
    (range : Window6436.low.bound H) (b0 : 0≤b) (bi : b≤i) (so : 4*v-3*i+b≤2*K-w)
    (src : i=1 → e=1) (hz : 0≤z)
    (hmc : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hw : r < w) (hwr : w = 2*G+a-r) (h2r : w ≤ 2*r+i-4*v)
    (h5 : 5*w ≤ 4*G+4*r-2*e+5*i+2)
    (ht : G = H →
      4*(K-r+w) ≤ 2*H ∨
      4*(K-r+w) = 3*H ∨
      (4*(K-r+w) = 4*H ∧ 0 ≤ L ∧ -H ≤ X) ∨
      (4*(K-r+w) = 5*H ∧ 0 ≤ X) ∨
      (4*(K-r+w) = 6*H ∧ 0 ≤ L) ∨
      7*H ≤ 4*(K-r+w)) :
    0 ≤ Window6436.low.score K r w G e c L X z v i b e a := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound, Window6436.score] at range ⊢
  have va : v = 1 → a = 1 := fun h => (hv1 h).1
  clear hK hs hv1 he1 hr
  let s := 2*K-w+3*i-4*v-b
  let y := 3*r-2*G
  have hS : 0 ≤ s := by unfold s; omega
  have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
  have hy2 : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
  have py : (y-e)%2=0 := by unfold y; omega
  have ps : (s-e-a-i-b)%2=0 := by unfold s; omega
  rcases hmc with h|h|h
  · obtain h₁|h₁|h₁|h₁|h₁|h₁ := ht h
    · omega
    · have residue : (2*s+6*a+9*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+9*H-6*i+8*v+2*b-10*e = 10*(r-e) := by
          unfold s
          linarith only [hwr,h,h₁]
        rw [rr]
        omega
      have bound : 0 ≤ 4304*s+3252*a+904*b+6228*i+3216*v-2260*e-57*H := by
        clear * - range ha hi hv va b0 bi he src hS residue
        clear_value s
        by_contra! bad
        have sm : a≤2 ∧ s≤2 := by clear residue; omega
        obtain ⟨ha0,hs0⟩ := sm; interval_cases a <;> interval_cases s <;> first | omega | grind (splits := 14) -ring
      unfold s at bound
      linarith only [bound,hwr,h,hc,hz,h₁,hL,hX]
    · omega
    · have residue : (2*s+6*a+7*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+7*H-6*i+8*v+2*b-10*e = 10*(r-e) := by
          unfold s
          linarith only [hwr,h,h₁.1]
        rw [rr]
        omega
      have bound : 0 ≤ 4304*s+3252*a+904*b+6228*i+3216*v-2260*e-31*H := by
        clear * - range ha hi hv va b0 bi he src hS residue
        clear_value s
        by_contra! bad
        have sm : a≤1 ∧ s≤1 := by clear residue; omega
        obtain ⟨ha0,hs0⟩ := sm; interval_cases a <;> interval_cases s <;> first | omega | grind (splits := 14) -ring
      unfold s at bound
      linarith only [bound,hwr,h,hc,hz,h₁,hL,hX]
    · have residue : (y+2*H)%3 = 0 := by unfold y; omega
      have bound : 0 ≤ 2152*y-2898*a-1020*b+5742*i-4200*v-678*e-7*H := by
        clear * - range ha hi hv va b0 bi he src hy hy2 py residue
        clear_value y
        grind (splits := 16) -ring
      unfold y at bound
      linarith only [bound,hwr,h,hc,hz,h₁,hX]
    · omega
  · have residue : (y+4*H)%3 = 0 := by unfold y; omega
    have bound : 0 ≤ 939*s+587*y-81*a-81*b+2925*i-444*v-678*e-4*H := by
      clear * - range ha hi hv va b0 bi he src hy hy2 py ps hS residue
      clear_value s y
      by_contra! bad
      have sm : a≤1 ∧ s≤1 := by clear residue ps py; omega
      have ny : y ≠ 0 := by
        intro ey
        clear * - range ey residue
        rcases range with rfl|rfl|rfl|rfl <;> omega
      have hm : H ≤ 128 := by clear * - range; omega
      clear residue range
      obtain ⟨ha0,hs0⟩ := sm
      interval_cases a <;> interval_cases s <;> by_cases i0 : i=0 <;> omega
    unfold s y at bound
    linarith only [bound,hwr,h,hc,hz,hL,hX]
  · have bound : 0 ≤ 939*s+587*y-81*a-81*b+2925*i-444*v-678*e+36*H := by
      clear * - range ha hi hv va b0 bi he src hy hy2 py ps hS
      clear_value s y
      grind (splits := 16) -ring
    unfold s y at bound
    linarith only [bound,hwr,h,hc,hz,hL,hX]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
