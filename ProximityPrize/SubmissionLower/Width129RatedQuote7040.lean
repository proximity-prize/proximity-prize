import ProximityPrize.SubmissionLower.Anchor25Q

set_option autoImplicit false

namespace Koala7000.Anchor25QCert

/-- The wider bank ceiling preserves the witness certified at width 128. -/
theorem quoteWithin_widen129 {m d r h H : ℕ}
    (hQuote : QuoteWithin true m d r h H (384,128,62,4200000)) :
    QuoteWithin true m d r h H (384,129,62,4200000) := by
  intro hh hhMax hr hrMax hd hdMax hTail
  obtain ⟨lo,hi,limit,hmLo,hmHi,hHi,hH,hp,hLive,offer⟩ := hQuote hh hhMax hr hrMax hd hdMax hTail
  refine ⟨lo,hi,limit,hmLo,hmHi,hHi,hH,hp,hLive,?_⟩
  intro a lam ha haMax hlam hlamMax
  obtain ⟨bk,s,c,mode,mc,p2,p3,hDegree,hWidth,hLayer,hSeed,hRest⟩ := offer ha haMax hlam hlamMax
  exact ⟨bk,s,c,mode,mc,p2,p3,hDegree,hWidth.trans (by decide),hLayer,hSeed,hRest⟩

#print axioms quoteWithin_widen129

end Koala7000.Anchor25QCert
