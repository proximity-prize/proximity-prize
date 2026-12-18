import ProximityPrize.SubmissionBinaryLower.Settle53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem Move48.Full {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
  (extra:Strong53 x z db (2*dt+du) back dt)
  {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
  {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4)
  (gate:Move48.limitCold51 x dt j (6224*loss) 0 0 ix):
  325223020740072-1085524375*x 1-3997480318*x 4-1330000000*x 5+
   1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*480+
   8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)≤17766125*back+5100000000000+12460000000*db:=by
 by_contra h
 exact m.settle53 extra (.full jn jt jo ln lm gate (le_of_not_ge h))
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
