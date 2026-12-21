import ProximityPrize.SubmissionLower.Tickets7049
import ProximityPrize.SubmissionLower.AnchorCover7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
noncomputable section


open Koala7000.Anchor25QCert

variable {d r h : ℕ}

theorem checked {m : ℕ} {cap : Ceiling} (hl : 391 ≤ m) (hu : m ≤ 3516) (count : ℕ)
    (book : ℕ → Ticket d r h) (ivs : List AQInterval)
    (hv : Verify d r h cap count book ivs = true) : Quote true m d r h cap := by
  apply quote_book (book := fun i => (book i).bank) (count := count) (ivs := ivs)
    (fun i => (book i).base.ha) hl hu (by decide)
  refine Rated.checkProfileCanon_of_cache
    (yTbl := fun i => (book i).base.tables) (pTbl := fun i => (book i).tail.tables)
    (ySt := fun i => (book i).base.stats) (pSt := fun i => (book i).tail.stats)
    (mask := fun _ => true)
    (fun i _ => (book i).base.ht.symm) (fun i _ => (book i).base.hs.symm) ?_
    (fun i _ => (book i).tail.ht.symm) (fun i _ => (book i).tail.hs.symm) hv
  simp


end
end Koala7049
