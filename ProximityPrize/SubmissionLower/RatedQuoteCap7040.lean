import ProximityPrize.SubmissionLower.Anchor25Q

set_option autoImplicit false

namespace Koala7000.Anchor25QCert

/-- Each coordinate of the offered bank can be increased independently. -/
def CeilingLE (small big : Ceiling) : Prop :=
  small.1 ≤ big.1 ∧ small.2.1 ≤ big.2.1 ∧
    small.2.2.1 ≤ big.2.2.1 ∧ small.2.2.2 ≤ big.2.2.2

instance (small big : Ceiling) : Decidable (CeilingLE small big) := by
  unfold CeilingLE
  infer_instance

theorem quoteWithin_capMono {hi : Bool} {m d r h H : ℕ} {small big : Ceiling}
    (le : CeilingLE small big) (claim : QuoteWithin hi m d r h H small) :
    QuoteWithin hi m d r h H big := by
  rcases small with ⟨ds,ws,us,seedSmall⟩
  rcases big with ⟨db,wb,ub,ab⟩
  obtain ⟨hd,hw,hu,ha⟩ := le
  intro hh hhMax hr hrMax hd0 hdMax hTail
  obtain ⟨lo,top,limit,hmLo,hmHi,hHi,hH,hp,hLive,offer⟩ :=
    claim hh hhMax hr hrMax hd0 hdMax hTail
  refine ⟨lo,top,limit,hmLo,hmHi,hHi,hH,hp,hLive,?_⟩
  intro a lam ha0 haMax hlam hlamMax
  obtain ⟨bk,s,c,mode,mc,p2,p3,hDegree,hWidth,hLayer,hSeed,hRest⟩ :=
    offer ha0 haMax hlam hlamMax
  exact ⟨bk,s,c,mode,mc,p2,p3,hDegree.trans hd,hWidth.trans hw,hLayer.trans hu,hSeed.trans ha,hRest⟩

#print axioms quoteWithin_capMono

end Koala7000.Anchor25QCert
