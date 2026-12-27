import ProximityPrize.SubmissionBinaryLower.StrongExtraG72
import ProximityPrize.SubmissionBinaryLower.StationaryEven72
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.EvenFinish72
import ProximityPrize.SubmissionBinaryLower.H16PassP067
import ProximityPrize.SubmissionBinaryLower.H16PassP167
import ProximityPrize.SubmissionBinaryLower.H16PassP267
import ProximityPrize.SubmissionBinaryLower.H16PassF067
import ProximityPrize.SubmissionBinaryLower.H16PassF167
import ProximityPrize.SubmissionBinaryLower.H16PassF267

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12500000
set_option maxRecDepth 7800
variable {x:ℕ→ℚ} {z back:ℚ}

theorem stationaryCases60 {x:ℕ→ℚ} {z back τ:ℚ} (base:Core48 x z) (gate:StableGuard72 x z)
 (src:SourceBounds72 x z) (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (pr:StrongExtraG72 x z 0 0 back 0 τ):Fits72 x z:=by
 have b:=base.plain53
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  by_cases hy:31000≤x 15-2*x 19
  ·exact (Tight71.relax (passF267 gate b ri le band fee prices hy band.cap) b.n3).relax72 b.n3
  have cap:320*joint≤2097152+133*(x 15-2*x 19):=((band.joint16 rfl).resolve_left hy).1
  rcases le_total (x 15-2*x 19) 11200 with h|h
  ·exact (Tight71.relax (passF067 gate b ri le band fee prices h band.cap) b.n3).relax72 b.n3
  exact (Tight71.relax (passF167 gate b ri le band fee prices h (le_of_not_ge hy) cap) b.n3).relax72 b.n3
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  by_cases hy:31000≤x 15-2*x 19
  ·exact (Tight71.relax (passP267 gate b ri le band fee prices hy band.cap) b.n3).relax72 b.n3
  have cap:320*joint≤2097152+133*(x 15-2*x 19):=((band.joint16 rfl).resolve_left hy).1
  rcases le_total (x 15-2*x 19) 11200 with h|h
  ·exact (Tight71.relax (passP067 gate b ri le band fee prices h band.cap) b.n3).relax72 b.n3
  exact (Tight71.relax (passP167 gate b ri le band fee prices h (le_of_not_ge hy) cap) b.n3).relax72 b.n3
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,pair65,w,_⟩⟩|⟨ri,le,h16|⟨P,lev,_,w,_⟩⟩
 ·exact early60 gate b ri le early
 ·cases m with
  | g => exact stationGx72 lev base gate src fan72 ri le w
  | f => exact stationFx72 lev base gate src fan72 ri le w
  | p => exact stationPx72 lev base gate src fan72 ri le w
  | a => exact stationAx72 lev base gate src fan72 ri le w
  | even => exact (ne rfl).elim
 ·exact (caseE16x72 gate b ri le h16).relax72 b.n3
 exact stationEx72 lev base gate src fan72 ri le w

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
