import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
namespace Koala6979.Proof08
noncomputable section

def flat96 (b j t l:ℕ) : Plan:=⟨b,j,t,b+5*j,0,⟨0,0,0⟩,0,0,0,0,l⟩
def free96_29 : Plan := flat96 29 13 1 90000000000000000

private theorem t₁:Covers free96_29 1 3 29 6:=
  checked 14 (fee free96_29 (cap free96_29 29 6) 14) rfl (by decide) (by unfold Allows; decide +kernel)

private theorem t₂:Covers free96_29 1 7 29 10:=
  checked 14 (fee free96_29 (cap free96_29 29 10) 14) rfl (by decide) (by unfold Allows; decide +kernel)

private theorem t₃:Covers free96_29 1 11 29 13:=
  checked 14 (fee free96_29 (cap free96_29 29 13) 14) rfl (by decide) (by unfold Allows; decide +kernel)

private theorem t₀:LowCovers free96_29 1 2 29 13:=
  checkedLow (lowerFee 29 13) rfl (by unfold Allows; decide +kernel)

theorem free96_29_cert:Certified free96_29 ∧ LowCertified free96_29:=
  ⟨byIndex 10 (byIndex 6 t₁ t₂) t₃,t₀⟩

end
end Koala6979.Proof08
