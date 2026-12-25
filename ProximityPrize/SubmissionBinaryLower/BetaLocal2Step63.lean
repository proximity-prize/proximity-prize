import ProximityPrize.SubmissionBinaryLower.BetaSmallOne65
import ProximityPrize.SubmissionBinaryLower.BetaSmallAlpha65
import ProximityPrize.SubmissionBinaryLower.BetaSmallTemp65
import ProximityPrize.SubmissionBinaryLower.BetaSmallTwin65
import ProximityPrize.SubmissionBinaryLower.BetaSmallWidth65
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
set_option maxHeartbeats 5000000
theorem paySmall65 {h W n0 n1 v den E i m:ℤ} {j:ℕ} (tot:Total65 h j W n0 n1 v den E i m)
 (h0:h=1∨h=2) (hm:0≤m)
 (no:¬274520*1000000≤1000000*W+2157363*n0+1078506*n1-1072975*v-131578*den):
 Rate.paid (low true) 4004610 W n0 n1 v den E i m ∨ Second65 W n0 n1 v den E i m:=by
 obtain ⟨A,R,H,Y₀,S,U,C,B,b,invoice⟩:=tot
 obtain ⟨hb,hu,hy,he,hc,hn,hf,ha⟩:=b
 by_cases prior:Rate.paid (low true) 4004610 W n0 n1 v den E i m
 ·exact .inl prior
 simp only [Rate.paid,low,ite_true] at prior
 push Not at prior no
 right
 rcases h0 with e|e<;>subst h
 ·exfalso
  have cost:=invoice _ _ (smallOne65 (j:=j) trivial)
  simp only [Rate.total,Mix.eval] at cost
  rcases ha with ha|ha <;> linarith only [hb,hu,hy,he,hc,hn,hf,ha,hm,no,prior,cost]
 by_cases z:j=0
 ·exfalso
  have cost:=invoice _ _ (smallAlpha65 z)
  simp only [Rate.total,Mix.eval] at cost
  rcases ha with ha|ha <;> linarith only [hb,hu,hy,he,hc,hn,hf,ha,hm,no,prior,cost]
 by_cases z1:j=1
 ·exfalso
  have cost:=invoice _ _ (smallTemp65 z1)
  simp only [Rate.total,Mix.eval] at cost
  rcases ha with ha|ha <;> linarith only [hb,hu,hy,he,hc,hn,hf,ha,hm,no,prior,cost]
 have z2:2≤j:=by omega
 unfold Second65
 constructor
 ·simp only [Rate.paid,twin65]
  have cost:=invoice _ _ (smallTwin65 z2)
  simp only [Rate.total,Mix.eval] at cost
  rcases ha with ha|ha <;> linarith only [hb,hu,hy,he,hc,hn,hf,ha,hm,no,prior,cost]
 ·skip
  have cost:=invoice _ _ (smallWidth65 z2)
  simp only [Rate.total,Mix.eval] at cost
  rcases ha with ha|ha <;> linarith only [hb,hu,hy,he,hc,hn,hf,ha,hm,no,prior,cost]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
