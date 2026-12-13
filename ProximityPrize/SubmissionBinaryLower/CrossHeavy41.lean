import Mathlib.Tactic.Linarith
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {a d b i e y r s : ℤ}

theorem root_heavy41 (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a ≠ 0)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (even : (r-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a)%8=0)
    (pm : a+e-i<2 ∨ a+e-i<r+4*s → (a+e-i)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0<r)
    (root : 2*a+5*d+2*i-4*b-3*r-s<0)
    (small : 2*a+5*d+2*i-4*b-3*r-2<0) : False := by
  rcases cut with h|h
  · have eq : r=a-y-i ∧ (d=0 ∨ d=1) ∧ i=b ∧ (a=4*d+3*y+i ∨ a=3*y+i-1) := by
      clear * - ha fee hi hy bs boost small h
      by_cases it : i=0 <;> by_cases y0 : y=0 <;> omega
    rcases eq with ⟨eq,ed,bi,ea⟩
    rcases ed with ed|ed <;> rcases ea with ea|ea <;> by_cases it : i=0 <;> grind (liaSteps := 1000) -ring
  · have eq : (a=0 ∨ a=1) ∧ 0≤d ∧ d≤3 ∧ (r=0 ∨ r=2) := by
      clear * - ha fee hi hy bs boost small h even
      by_cases it : i=0 <;> by_cases a0 : a=0 <;> omega
    rcases eq with ⟨ea,dp,dl,er⟩
    rcases ea with ea|ea <;> rcases er with er|er <;> by_cases it : i=0 <;> grind (liaSteps := 1200) -ring

theorem flat_heavy41 {H Ex : ℤ}
    (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a ≠ 0)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (even : (r-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a)%8=0)
    (pm : a+e-i<2 ∨ a+e-i<r+4*s → (a+e-i)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0<r)
    (hc : 0 ≤ H ∧ H ≤ Ex ∧ H+i ≤ 1) (site : e=1 → i=0 → 0<a → 1 ≤ Ex)
    (hx : (5*r+4*s+2*i-2*a+4*H)%8=0)
    (bad : 13*a+26*d-6*(a%2)+y-7*i-8*b+4*Ex-19*r<0) :
    False := by
  rcases cut with h|h
  · have eq : r=a-y-i ∧ 0≤d ∧ d≤3 ∧ (a=4*d+3*y+i ∨ a=4*d+3*y+i-1) := by
      clear * - ha fee hi hy bs boost bad h hc
      by_cases it : i=0 <;> by_cases y0 : y=0 <;> omega
    rcases eq with ⟨eq,dp,dl,ea⟩
    rcases ea with ea|ea <;> by_cases it : i=0 <;> by_cases yt : y=0 <;> grind (liaSteps := 1000) -ring
  · have eq : (a=0 ∨ a=1) ∧ 0≤d ∧ d≤19 ∧ 0≤r ∧ r≤24 := by
      clear * - ha fee hi hy bs boost bad h hc even
      by_cases it : i=0 <;> by_cases a0 : a=0 <;> omega
    rcases eq with ⟨ea,dp,dl,rl,ru⟩
    have ed : 4*d+2-2*e-3*r≤2 := by
      clear * - ha fee hi hy bs boost bad h hc even ea dp
      rcases ea with ea|ea <;> by_cases it : i=0 <;> omega
    rcases ea with ea|ea <;> by_cases it : i=0 <;> by_cases yt : y=0 <;> grind (liaSteps := 2100) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
