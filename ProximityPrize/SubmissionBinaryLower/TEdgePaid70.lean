import ProximityPrize.SubmissionBinaryLower.Refund73
import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70
import ProximityPrize.SubmissionBinaryLower.TEdgePart1x70
import ProximityPrize.SubmissionBinaryLower.TEdgePart2x70
import ProximityPrize.SubmissionBinaryLower.TEdgePart3x70
set_option linter.all false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430

theorem edgePaid70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (rg:EdgeRange70 H y m)
 {j l cash:ℕ} (refund:Refund73 x j l db dp cash m) (lj:l+2=j) (hs:h=2^l):
 EdgePaid73 x db dp cash:=by
 have hh:=ac.hh
 have scale (k:ℕ) (p:H=4*(2:ℤ)^k):l=k:=scale73 (by rw[hs] at hh;omega)
 have above (k:ℕ) (p:4*(2:ℤ)^k≤H):k≤l:=by
  apply (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).le_iff_le.mp
  rw[hs] at hh;omega
 rcases rg with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row
 ·left;exact edgeAccount0x70 ac row
 ·right;left;exact ⟨edgeAccount1x70 ac row,refund.EdgeLine1 lj (scale 3 (by change H=32;exact row.1))⟩
 ·right;right;left;exact edgeAccount2x70 ac row
 ·right;right;right;left;exact edgeAccount3x70 ac row
 ·right;right;right;right;left;exact edgeAccount4x70 ac row
 ·right;right;right;right;right;left;exact edgeAccount5x70 ac row
 ·right;right;right;right;right;right;left;exact ⟨edgeAccount6x70 ac row,refund.EdgeLine6 lj (scale 4 (by change H=64;exact row.1))⟩
 ·right;right;right;right;right;right;right;left;exact ⟨edgeAccount7x70 ac row,refund.EdgeLine7 lj (scale 4 (by change H=64;exact row.1))⟩
 ·right;right;right;right;right;right;right;right;left;exact ⟨edgeAccount8x70 ac row,refund.EdgeLine8 lj (scale 5 (by change H=128;exact row.1)) (by
   have b:=Int.cast_le (R:=ℚ).mpr row.2.2.2
   push_cast at b
   linarith only [b,ac.yd])⟩
 ·right;right;right;right;right;right;right;right;right;left;exact ⟨edgeAccount9x70 ac row,refund.EdgeLine9 lj (scale 5 (by change H=128;exact row.1))⟩
 ·right;right;right;right;right;right;right;right;right;right;left;exact ⟨edgeAccount10x70 ac row,refund.EdgeLine10 lj (scale 6 (by change H=256;exact row.1))⟩
 ·right;right;right;right;right;right;right;right;right;right;right;left;exact ⟨edgeAccount11x70 ac row,refund.EdgeLine11 lj (scale 6 (by change H=256;exact row.1))⟩
 ·right;right;right;right;right;right;right;right;right;right;right;right;left;exact ⟨edgeAccount12x70 ac row,refund.EdgeLine12 lj (scale 7 (by change H=512;exact row.1))⟩
 ·right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact ⟨edgeAccount13x70 ac row,refund.EdgeLine13 lj (scale 7 (by change H=512;exact row.1))⟩
 ·right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;exact ⟨edgeAccount14x70 ac row,refund.EdgeLine14 lj (scale 8 (by change H=1024;exact row.1))⟩
 ·right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;exact ⟨edgeAccount15x70 ac row,refund.EdgeLine15 lj (above 8 (by change 1024≤H;exact row.1))⟩
end ProximityPrize.SubmissionBinaryLower.T60
