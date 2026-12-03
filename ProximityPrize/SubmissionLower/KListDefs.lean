import ProximityPrize.SubmissionLower.DdZZ6ou4c
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

/-! Actual scalar lists at agreement 179720. Tariff and donor budget use exact
natural computations. Geometry is adapted from the public 6970 list proof. -/
namespace Koala6971.Profile
abbrev agreement : ℕ := 179720
abbrev listCap : ℕ := 57521652379574
end Koala6971.Profile
-- Source: ProximityPrize.SubmissionLower.ProfileList
section Z6969Source2215
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 12000

namespace Koala6971.ProfileList
noncomputable section
open i4 PolynomialDifferential
open P5_8 (Equation small bo8 Moments small_shape donor_shape)
open scoped BigOperators
abbrev A := Profile.agreement
abbrev donorMargin : ℕ := 25385110093743340

theorem agreement_ok :aRk A:=⟨by decide,by decide,by decide,by decide⟩
theorem donor_width :bo8.m≤bo8.m*A-N*bo8.B:= by decide
private theorem stack_le {a :ℕ} {s :Source} {r :ℕ} (hs :Rz s)
    (hw:s.m≤ s.m*a-N*s.B) (hr :aWw s (s.B+1)≤ r) (w:Node→K) :
    Vv a s w≤n*r := by
  have ht:axY s (s.B+1) := by
    intro j hj hj'
    have :=(hs.support j hj).1
    omega
  exact (cw9.proof a s hs hw w).trans
    (Nat.mul_le_mul_left _ ((a9M.proof a s (s.B+1) hs hw le_rfl ht).trans hr))
theorem donor_surplus (w : Node → K) :
    Vv A bo8 w + donorMargin ≤ Fintype.card (apU A bo8) := by
  obtain ⟨hr, hm⟩ := P5_8_2.of_children qHvCGFa.proof qNtJgmd.proof qZtSHva.proof P6_8_1.proof
  have hR:=stack_le donor_shape donor_width hr w
  have hdim:=cqa A bo8 donor_shape donor_width
  rcases hm with ⟨hT,hS,hV⟩
  rw [hT,hS,hV] at hdim
  have hnum :n*0x62703852f02+donorMargin+N*0x1098bf757c00 =
      bo8.m*A*0x12e20e912+0x5e143ee4d6c:= by decide
  omega


end
end Koala6971.ProfileList
end Z6969Source2215

