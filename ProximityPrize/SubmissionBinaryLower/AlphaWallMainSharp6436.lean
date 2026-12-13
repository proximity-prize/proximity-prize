import Mathlib.Tactic.IntervalCases
import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {K r w e v i a H G c L X b z : ℤ} {t : Window6436}

theorem Point6435.main6436_sharp (q : Point6435 K r w e v i a H G c L X)
    (range : Window6436.sharp.bound H) (b0 : 0≤b) (bi : b≤i) (so : 4*v-3*i+b≤2*K-w)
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
    0 ≤ Window6436.sharp.score K r w G e c L X z v i b e a := by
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
      have bound : 0 ≤ 19704*s+15112*a+19704*b+11828*i+14216*v-16420*e+2960*(a-a%2)+8*H := by
        clear * - range ha hi hv va b0 bi he src hS residue
        clear_value s
        by_contra! bad
        have sm : a≤0 ∧ s≤0 := by clear residue; omega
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
      have bound : 0 ≤ 19704*s+15112*a+19704*b+11828*i+14216*v-16420*e+2960*(a-a%2)-136*H := by
        clear * - range ha hi hv va b0 bi he src hS residue
        clear_value s
        by_contra! bad
        have sm : a≤2 ∧ s≤2 := by clear residue; omega
        obtain ⟨ha0,hs0⟩ := sm; interval_cases a <;> interval_cases s <;> first | omega | grind (splits := 14) -ring
      unfold s at bound
      linarith only [bound,hwr,h,hc,hz,h₁,hL,hX]
    · have residue : (y+2*H)%3 = 0 := by unfold y; omega
      have bound : 0 ≤ 9852*y-13200*a+21282*i-19380*v-4926*e+888*(a-a%2)-18*H := by
        clear * - range ha hi hv va b0 bi he src hy hy2 py residue
        clear_value y
        by_cases v1 : v=1
        · have av := va v1; subst a; first | omega | grind (splits := 14) -ring
        have v0 : v=0 := by omega
        clear v1 va
        subst v
        by_cases high : 14 ≤ a
        · clear residue py; omega
        interval_cases a <;> first | omega | grind (splits := 14) -ring
      unfold y at bound
      linarith only [bound,hwr,h,hc,hz,h₁,hX]
    · omega
  · have residue : (y+4*H)%3 = 0 := by unfold y; omega
    have bound : 0 ≤ 4248*s+2772*y-456*a+4248*b+8538*i-2388*v-4926*e+888*(a-a%2) := by
      clear * - range ha hi hv va b0 bi he src hy hy2 py ps hS residue
      clear_value s y
      by_contra! bad
      have sm : a≤1 ∧ s≤1 := by clear residue ps py; omega
      obtain ⟨ha0,hs0⟩ := sm; interval_cases a <;> interval_cases s <;> first | omega | grind (splits := 14) -ring
    unfold s y at bound
    linarith only [bound,hwr,h,hc,hz,hL,hX]
  · have bound : 0 ≤ 4248*s+2772*y-456*a+4248*b+8538*i-2388*v-4926*e+888*(a-a%2)+186*H := by
      clear * - range ha hi hv va b0 bi he src hy hy2 py ps hS
      clear_value s y
      omega
    unfold s y at bound
    linarith only [bound,hwr,h,hc,hz,hL,hX]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
