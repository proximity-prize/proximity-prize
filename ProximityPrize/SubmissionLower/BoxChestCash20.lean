import ProximityPrize.SubmissionLower.BranchArea20
set_option linter.all false
set_option Elab.async false
namespace aaa.bF1.bGQ
theorem Net.bH2{D n a b p o f g w c c':ℕ}
  (h:Net D n a b p o f g w c)(hc:c≤c'):Net D n a b p o f g w c':=by
 refine⟨h.char,h.constant,?_⟩
 intro d hd hn
 obtain⟨u,t,v,z,hz,hw,ad3,hrest⟩:=h.rate d hd hn
 exact⟨u,t,v,z,hz,hw,ad3.trans (Nat.mul_le_mul_left z (Nat.mul_le_mul_right d hc)),hrest⟩
end aaa.bF1.bGQ
