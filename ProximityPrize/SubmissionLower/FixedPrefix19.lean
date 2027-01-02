import ProximityPrize.SubmissionLower.OrchardPrefix19
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Range
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace aaa.aeP
private def gWd:Bool:=
 (List.range 146).all fun u=>(List.range 43).all fun i=>
  decide (gWe (i-1) u≤gWe i u ∧
   gWe i (u-1)≤gWe i u)
private theorem gWc:gWd=true:=by decide+kernel
theorem gWe.step{i u:ℕ}(hi:i≤42)(hu:u≤145):
  gWe (i-1) u≤gWe i u∧gWe i (u-1)≤gWe i u:=by
 have h:=gWc
 unfold gWd at h
 exact of_decide_eq_true (List.all_eq_true.mp
  (List.all_eq_true.mp h u (List.mem_range.mpr (by omega))) i
  (List.mem_range.mpr (by omega)))
theorem gWe.mono{i j u v:ℕ}(h:i≤j)(g:u≤v)
  (hj:j≤42)(hv:v≤145):gWe i u≤gWe j v:=by
 refine le_trans (b:=gWe j u) ?_ ?_
 · induction j,h using Nat.le_induction with
   | base=>exact le_rfl
   | succ n hn ih=>
    exact(ih (by omega)).trans (gWe.step hj (g.trans hv)).1
 induction v,g using Nat.le_induction with
 | base=>exact le_rfl
 | succ n hn ih=>
  exact(ih (by omega)).trans (gWe.step hj hv).2
theorem giI.mono{b c u v:ℕ}(h:b≤c)(g:u≤v):
  giI b u≤giI c v:=by
 unfold giI
 apply gWe.mono<;>omega
end aaa.aeP
