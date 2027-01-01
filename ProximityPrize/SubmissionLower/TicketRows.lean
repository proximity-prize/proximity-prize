import ProximityPrize.SubmissionLower.YCost18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Bevel
-- For a fixed page the lower bound on depth is the ceiling in Ticket.check.
-- Record each excess over that bound. The fields from low to high are top
-- (23 bits), excess scale (11 bits), charge (c bits), trim (r bits) and
-- excess depth (s bits). Zero widths denote a zero field throughout a run.
def ticketRows(A d c r s:ℕ):ℕ→ℕ→ List Ticket
 | 0,_=>[]
 | n+1,v=>
  let j:=v%8388608
  let e:=d+v/8388608%2048
  let t:=v/17179869184
  let u:=t/2^c
  let w:=u/2^r
  let m:=(e*(j+47215)+j+131071*A+178285)/178286+w%2^s
  ⟨m,e,j,t%2^c,u%2^r⟩ :: ticketRows A d c r s n (w/2^s)
end Aster71.Bevel
