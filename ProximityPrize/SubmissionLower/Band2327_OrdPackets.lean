import ProximityPrize.SubmissionLower.Band2327_MainPlans0
import ProximityPrize.SubmissionLower.Band2327_MainPlans1
import ProximityPrize.SubmissionLower.Band2327_MainPlans2
import ProximityPrize.SubmissionLower.Band2327_OrdPlans0
import ProximityPrize.SubmissionLower.Band2327_OrdPlans1
import ProximityPrize.SubmissionLower.Band2327_OrdPacketCore
import ProximityPrize.SubmissionLower.Band2327_OrdExact

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons0
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4925,184,6794,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons0.plan Koala6971.Band2327.RescueData.QuadraticSingletons0.plan Koala6971.Band2327.RescueData.QuadraticSingletons0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 19 19 307309 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons0.plan, Koala6971.Band2327.MainCases.QuadraticSingletons0.price, Koala6971.Band2327.MainCases.QuadraticSingletons0.valid, Koala6971.Band2327.MainCases.QuadraticSingletons0.priced, Koala6971.Band2327.MainCases.QuadraticSingletons0.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons0.plan, Koala6971.Band2327.RescueData.QuadraticSingletons0.price, Koala6971.Band2327.RescueData.QuadraticSingletons0.sources, Koala6971.Band2327.RescueData.QuadraticSingletons0.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, 179387070743413747, by
     rw [← Koala6971.Band2327.OrdExact.QuadraticSingletons0.fee_eq]
     exact @Research6970.Height2313.Lower6960.Prefix6969Pair.MainAllowance.pointwise _ _ _ _ Koala6971.Band2327.OrdExact.QuadraticSingletons0.pointwise⟩
theorem fee_exact : data.fee = 236881949374127391 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons0

namespace Koala6971.Band2327.Early.NearSavedRepricedHelperCases0
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4212,73,1077,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.RepricedHelperCases0.plan Koala6971.Band2327.RescueData.RepricedHelperCases0.plan Koala6971.Band2327.RescueData.RepricedHelperCases0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 41 56 385913 :=
  ⟨Koala6971.Band2327.MainCases.RepricedHelperCases0.plan, Koala6971.Band2327.MainCases.RepricedHelperCases0.price, Koala6971.Band2327.MainCases.RepricedHelperCases0.valid, Koala6971.Band2327.MainCases.RepricedHelperCases0.priced, Koala6971.Band2327.MainCases.RepricedHelperCases0.sources,
   Koala6971.Band2327.RescueData.RepricedHelperCases0.plan, Koala6971.Band2327.RescueData.RepricedHelperCases0.price, Koala6971.Band2327.RescueData.RepricedHelperCases0.sources, Koala6971.Band2327.RescueData.RepricedHelperCases0.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, 157917121931530510, by
     rw [← Koala6971.Band2327.OrdExact.RepricedHelperCases0.fee_eq]
     exact @Research6970.Height2313.Lower6960.Prefix6969Pair.MainAllowance.pointwise _ _ _ _ Koala6971.Band2327.OrdExact.RepricedHelperCases0.pointwise⟩
theorem fee_exact : data.fee = 229983663507721781 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedRepricedHelperCases0

namespace Koala6971.Band2327.Early.NearSavedRepricedHelperCases1
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4378,66,997,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.RepricedHelperCases1.plan Koala6971.Band2327.RescueData.RepricedHelperCases1.plan Koala6971.Band2327.RescueData.RepricedHelperCases1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 5 26 40 643189 :=
  ⟨Koala6971.Band2327.MainCases.RepricedHelperCases1.plan, Koala6971.Band2327.MainCases.RepricedHelperCases1.price, Koala6971.Band2327.MainCases.RepricedHelperCases1.valid, Koala6971.Band2327.MainCases.RepricedHelperCases1.priced, Koala6971.Band2327.MainCases.RepricedHelperCases1.sources,
   Koala6971.Band2327.RescueData.RepricedHelperCases1.plan, Koala6971.Band2327.RescueData.RepricedHelperCases1.price, Koala6971.Band2327.RescueData.RepricedHelperCases1.sources, Koala6971.Band2327.RescueData.RepricedHelperCases1.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, 163333168789896642, by
     rw [← Koala6971.Band2327.OrdExact.RepricedHelperCases1.fee_eq]
     exact @Research6970.Height2313.Lower6960.Prefix6969Pair.MainAllowance.pointwise _ _ _ _ Koala6971.Band2327.OrdExact.RepricedHelperCases1.pointwise⟩
theorem fee_exact : data.fee = 228679033293758274 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedRepricedHelperCases1

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons0
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5300,179,6868,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons0.plan Koala6971.Band2327.RescueData.CubicSingletons0.plan Koala6971.Band2327.RescueData.CubicSingletons0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 4 4 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons0.plan, Koala6971.Band2327.MainCases.CubicSingletons0.price, Koala6971.Band2327.MainCases.CubicSingletons0.valid, Koala6971.Band2327.MainCases.CubicSingletons0.priced, Koala6971.Band2327.MainCases.CubicSingletons0.sources,
   Koala6971.Band2327.RescueData.CubicSingletons0.plan, Koala6971.Band2327.RescueData.CubicSingletons0.price, Koala6971.Band2327.RescueData.CubicSingletons0.sources, Koala6971.Band2327.RescueData.CubicSingletons0.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons0.price.fee, .standard⟩
theorem fee_exact : data.fee = 223656588766884867 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons0

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons1
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5265,231,6117,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons1.plan Koala6971.Band2327.RescueData.CubicSingletons1.plan Koala6971.Band2327.RescueData.CubicSingletons1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 5 5 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons1.plan, Koala6971.Band2327.MainCases.CubicSingletons1.price, Koala6971.Band2327.MainCases.CubicSingletons1.valid, Koala6971.Band2327.MainCases.CubicSingletons1.priced, Koala6971.Band2327.MainCases.CubicSingletons1.sources,
   Koala6971.Band2327.RescueData.CubicSingletons1.plan, Koala6971.Band2327.RescueData.CubicSingletons1.price, Koala6971.Band2327.RescueData.CubicSingletons1.sources, Koala6971.Band2327.RescueData.CubicSingletons1.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons1.price.fee, .standard⟩
theorem fee_exact : data.fee = 224684115513002629 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons1

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons10
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4968,132,4174,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons10.plan Koala6971.Band2327.RescueData.CubicSingletons10.plan Koala6971.Band2327.RescueData.CubicSingletons10.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 14 14 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons10.plan, Koala6971.Band2327.MainCases.CubicSingletons10.price, Koala6971.Band2327.MainCases.CubicSingletons10.valid, Koala6971.Band2327.MainCases.CubicSingletons10.priced, Koala6971.Band2327.MainCases.CubicSingletons10.sources,
   Koala6971.Band2327.RescueData.CubicSingletons10.plan, Koala6971.Band2327.RescueData.CubicSingletons10.price, Koala6971.Band2327.RescueData.CubicSingletons10.sources, Koala6971.Band2327.RescueData.CubicSingletons10.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons10.price.fee, .standard⟩
theorem fee_exact : data.fee = 231634284570778358 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons10

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons11
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4935,132,3742,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons11.plan Koala6971.Band2327.RescueData.CubicSingletons11.plan Koala6971.Band2327.RescueData.CubicSingletons11.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 15 15 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons11.plan, Koala6971.Band2327.MainCases.CubicSingletons11.price, Koala6971.Band2327.MainCases.CubicSingletons11.valid, Koala6971.Band2327.MainCases.CubicSingletons11.priced, Koala6971.Band2327.MainCases.CubicSingletons11.sources,
   Koala6971.Band2327.RescueData.CubicSingletons11.plan, Koala6971.Band2327.RescueData.CubicSingletons11.price, Koala6971.Band2327.RescueData.CubicSingletons11.sources, Koala6971.Band2327.RescueData.CubicSingletons11.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons11.price.fee, .standard⟩
theorem fee_exact : data.fee = 229137143643820839 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons11

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons12
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4902,124,3618,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons12.plan Koala6971.Band2327.RescueData.CubicSingletons12.plan Koala6971.Band2327.RescueData.CubicSingletons12.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 16 16 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons12.plan, Koala6971.Band2327.MainCases.CubicSingletons12.price, Koala6971.Band2327.MainCases.CubicSingletons12.valid, Koala6971.Band2327.MainCases.CubicSingletons12.priced, Koala6971.Band2327.MainCases.CubicSingletons12.sources,
   Koala6971.Band2327.RescueData.CubicSingletons12.plan, Koala6971.Band2327.RescueData.CubicSingletons12.price, Koala6971.Band2327.RescueData.CubicSingletons12.sources, Koala6971.Band2327.RescueData.CubicSingletons12.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons12.price.fee, .standard⟩
theorem fee_exact : data.fee = 229077917548810884 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons12

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons13
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4870,133,3347,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons13.plan Koala6971.Band2327.RescueData.CubicSingletons13.plan Koala6971.Band2327.RescueData.CubicSingletons13.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 17 17 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons13.plan, Koala6971.Band2327.MainCases.CubicSingletons13.price, Koala6971.Band2327.MainCases.CubicSingletons13.valid, Koala6971.Band2327.MainCases.CubicSingletons13.priced, Koala6971.Band2327.MainCases.CubicSingletons13.sources,
   Koala6971.Band2327.RescueData.CubicSingletons13.plan, Koala6971.Band2327.RescueData.CubicSingletons13.price, Koala6971.Band2327.RescueData.CubicSingletons13.sources, Koala6971.Band2327.RescueData.CubicSingletons13.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons13.price.fee, .standard⟩
theorem fee_exact : data.fee = 226077943418134871 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons13

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons14
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,5000,124,3119,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons14.plan Koala6971.Band2327.RescueData.CubicSingletons14.plan Koala6971.Band2327.RescueData.CubicSingletons14.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 18 18 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons14.plan, Koala6971.Band2327.MainCases.CubicSingletons14.price, Koala6971.Band2327.MainCases.CubicSingletons14.valid, Koala6971.Band2327.MainCases.CubicSingletons14.priced, Koala6971.Band2327.MainCases.CubicSingletons14.sources,
   Koala6971.Band2327.RescueData.CubicSingletons14.plan, Koala6971.Band2327.RescueData.CubicSingletons14.price, Koala6971.Band2327.RescueData.CubicSingletons14.sources, Koala6971.Band2327.RescueData.CubicSingletons14.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons14.price.fee, .standard⟩
theorem fee_exact : data.fee = 225036121853811400 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons14

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons15
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4806,124,2966,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons15.plan Koala6971.Band2327.RescueData.CubicSingletons15.plan Koala6971.Band2327.RescueData.CubicSingletons15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 19 19 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons15.plan, Koala6971.Band2327.MainCases.CubicSingletons15.price, Koala6971.Band2327.MainCases.CubicSingletons15.valid, Koala6971.Band2327.MainCases.CubicSingletons15.priced, Koala6971.Band2327.MainCases.CubicSingletons15.sources,
   Koala6971.Band2327.RescueData.CubicSingletons15.plan, Koala6971.Band2327.RescueData.CubicSingletons15.price, Koala6971.Band2327.RescueData.CubicSingletons15.sources, Koala6971.Band2327.RescueData.CubicSingletons15.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons15.price.fee, .standard⟩
theorem fee_exact : data.fee = 223665173198689839 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons15

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons16
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4774,124,2739,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons16.plan Koala6971.Band2327.RescueData.CubicSingletons16.plan Koala6971.Band2327.RescueData.CubicSingletons16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 20 20 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons16.plan, Koala6971.Band2327.MainCases.CubicSingletons16.price, Koala6971.Band2327.MainCases.CubicSingletons16.valid, Koala6971.Band2327.MainCases.CubicSingletons16.priced, Koala6971.Band2327.MainCases.CubicSingletons16.sources,
   Koala6971.Band2327.RescueData.CubicSingletons16.plan, Koala6971.Band2327.RescueData.CubicSingletons16.price, Koala6971.Band2327.RescueData.CubicSingletons16.sources, Koala6971.Band2327.RescueData.CubicSingletons16.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons16.price.fee, .standard⟩
theorem fee_exact : data.fee = 223077003255544823 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons16

namespace Koala6971.Band2327.Early.NearSavedHighQuadraticUpper0
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4267,69,1058,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HighQuadraticUpper0.plan Koala6971.Band2327.RescueData.HighQuadraticUpper0.plan Koala6971.Band2327.RescueData.HighQuadraticUpper0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 41 50 296041 :=
  ⟨Koala6971.Band2327.MainCases.HighQuadraticUpper0.plan, Koala6971.Band2327.MainCases.HighQuadraticUpper0.price, Koala6971.Band2327.MainCases.HighQuadraticUpper0.valid, Koala6971.Band2327.MainCases.HighQuadraticUpper0.priced, Koala6971.Band2327.MainCases.HighQuadraticUpper0.sources,
   Koala6971.Band2327.RescueData.HighQuadraticUpper0.plan, Koala6971.Band2327.RescueData.HighQuadraticUpper0.price, Koala6971.Band2327.RescueData.HighQuadraticUpper0.sources, Koala6971.Band2327.RescueData.HighQuadraticUpper0.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HighQuadraticUpper0.price.fee, .standard⟩
theorem fee_exact : data.fee = 205998037134105284 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHighQuadraticUpper0

namespace Koala6971.Band2327.Early.NearSavedHighQuadraticUpper1
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4055,50,865,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HighQuadraticUpper1.plan Koala6971.Band2327.RescueData.HighQuadraticUpper1.plan Koala6971.Band2327.RescueData.HighQuadraticUpper1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 51 56 292903 :=
  ⟨Koala6971.Band2327.MainCases.HighQuadraticUpper1.plan, Koala6971.Band2327.MainCases.HighQuadraticUpper1.price, Koala6971.Band2327.MainCases.HighQuadraticUpper1.valid, Koala6971.Band2327.MainCases.HighQuadraticUpper1.priced, Koala6971.Band2327.MainCases.HighQuadraticUpper1.sources,
   Koala6971.Band2327.RescueData.HighQuadraticUpper1.plan, Koala6971.Band2327.RescueData.HighQuadraticUpper1.price, Koala6971.Band2327.RescueData.HighQuadraticUpper1.sources, Koala6971.Band2327.RescueData.HighQuadraticUpper1.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HighQuadraticUpper1.price.fee, .standard⟩
theorem fee_exact : data.fee = 195365380518039602 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHighQuadraticUpper1

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons1
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5055,184,5979,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons1.plan Koala6971.Band2327.RescueData.QuadraticSingletons1.plan Koala6971.Band2327.RescueData.QuadraticSingletons1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 20 20 307193 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons1.plan, Koala6971.Band2327.MainCases.QuadraticSingletons1.price, Koala6971.Band2327.MainCases.QuadraticSingletons1.valid, Koala6971.Band2327.MainCases.QuadraticSingletons1.priced, Koala6971.Band2327.MainCases.QuadraticSingletons1.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons1.plan, Koala6971.Band2327.RescueData.QuadraticSingletons1.price, Koala6971.Band2327.RescueData.QuadraticSingletons1.sources, Koala6971.Band2327.RescueData.QuadraticSingletons1.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, 180083775531811787, by
     rw [← Koala6971.Band2327.OrdExact.QuadraticSingletons1.fee_eq]
     exact @Research6970.Height2313.Lower6960.Prefix6969Pair.MainAllowance.pointwise _ _ _ _ Koala6971.Band2327.OrdExact.QuadraticSingletons1.pointwise⟩
theorem fee_exact : data.fee = 235086233119274481 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons1

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons10
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4594,136,1873,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons10.plan Koala6971.Band2327.RescueData.QuadraticSingletons10.plan Koala6971.Band2327.RescueData.QuadraticSingletons10.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 29 29 305888 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons10.plan, Koala6971.Band2327.MainCases.QuadraticSingletons10.price, Koala6971.Band2327.MainCases.QuadraticSingletons10.valid, Koala6971.Band2327.MainCases.QuadraticSingletons10.priced, Koala6971.Band2327.MainCases.QuadraticSingletons10.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons10.plan, Koala6971.Band2327.RescueData.QuadraticSingletons10.price, Koala6971.Band2327.RescueData.QuadraticSingletons10.sources, Koala6971.Band2327.RescueData.QuadraticSingletons10.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons10.price.fee, .standard⟩
theorem fee_exact : data.fee = 208161305749003975 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons10

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons11
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4564,124,1732,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons11.plan Koala6971.Band2327.RescueData.QuadraticSingletons11.plan Koala6971.Band2327.RescueData.QuadraticSingletons11.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 30 30 305713 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons11.plan, Koala6971.Band2327.MainCases.QuadraticSingletons11.price, Koala6971.Band2327.MainCases.QuadraticSingletons11.valid, Koala6971.Band2327.MainCases.QuadraticSingletons11.priced, Koala6971.Band2327.MainCases.QuadraticSingletons11.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons11.plan, Koala6971.Band2327.RescueData.QuadraticSingletons11.price, Koala6971.Band2327.RescueData.QuadraticSingletons11.sources, Koala6971.Band2327.RescueData.QuadraticSingletons11.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons11.price.fee, .standard⟩
theorem fee_exact : data.fee = 207139967795039370 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons11

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons12
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4534,116,1589,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons12.plan Koala6971.Band2327.RescueData.QuadraticSingletons12.plan Koala6971.Band2327.RescueData.QuadraticSingletons12.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 31 31 305532 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons12.plan, Koala6971.Band2327.MainCases.QuadraticSingletons12.price, Koala6971.Band2327.MainCases.QuadraticSingletons12.valid, Koala6971.Band2327.MainCases.QuadraticSingletons12.priced, Koala6971.Band2327.MainCases.QuadraticSingletons12.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons12.plan, Koala6971.Band2327.RescueData.QuadraticSingletons12.price, Koala6971.Band2327.RescueData.QuadraticSingletons12.sources, Koala6971.Band2327.RescueData.QuadraticSingletons12.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons12.price.fee, .standard⟩
theorem fee_exact : data.fee = 205654844172582601 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons12

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons13
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4505,111,1419,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons13.plan Koala6971.Band2327.RescueData.QuadraticSingletons13.plan Koala6971.Band2327.RescueData.QuadraticSingletons13.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 32 32 305346 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons13.plan, Koala6971.Band2327.MainCases.QuadraticSingletons13.price, Koala6971.Band2327.MainCases.QuadraticSingletons13.valid, Koala6971.Band2327.MainCases.QuadraticSingletons13.priced, Koala6971.Band2327.MainCases.QuadraticSingletons13.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons13.plan, Koala6971.Band2327.RescueData.QuadraticSingletons13.price, Koala6971.Band2327.RescueData.QuadraticSingletons13.sources, Koala6971.Band2327.RescueData.QuadraticSingletons13.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons13.price.fee, .standard⟩
theorem fee_exact : data.fee = 203528706246340159 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons13

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons14
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4476,105,1394,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons14.plan Koala6971.Band2327.RescueData.QuadraticSingletons14.plan Koala6971.Band2327.RescueData.QuadraticSingletons14.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 33 33 305153 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons14.plan, Koala6971.Band2327.MainCases.QuadraticSingletons14.price, Koala6971.Band2327.MainCases.QuadraticSingletons14.valid, Koala6971.Band2327.MainCases.QuadraticSingletons14.priced, Koala6971.Band2327.MainCases.QuadraticSingletons14.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons14.plan, Koala6971.Band2327.RescueData.QuadraticSingletons14.price, Koala6971.Band2327.RescueData.QuadraticSingletons14.sources, Koala6971.Band2327.RescueData.QuadraticSingletons14.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons14.price.fee, .standard⟩
theorem fee_exact : data.fee = 203348100472889700 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons14

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons15
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4448,97,1267,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons15.plan Koala6971.Band2327.RescueData.QuadraticSingletons15.plan Koala6971.Band2327.RescueData.QuadraticSingletons15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 34 34 304955 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons15.plan, Koala6971.Band2327.MainCases.QuadraticSingletons15.price, Koala6971.Band2327.MainCases.QuadraticSingletons15.valid, Koala6971.Band2327.MainCases.QuadraticSingletons15.priced, Koala6971.Band2327.MainCases.QuadraticSingletons15.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons15.plan, Koala6971.Band2327.RescueData.QuadraticSingletons15.price, Koala6971.Band2327.RescueData.QuadraticSingletons15.sources, Koala6971.Band2327.RescueData.QuadraticSingletons15.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons15.price.fee, .standard⟩
theorem fee_exact : data.fee = 201025993107549042 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons15

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons16
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4420,89,1223,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons16.plan Koala6971.Band2327.RescueData.QuadraticSingletons16.plan Koala6971.Band2327.RescueData.QuadraticSingletons16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 35 35 304751 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons16.plan, Koala6971.Band2327.MainCases.QuadraticSingletons16.price, Koala6971.Band2327.MainCases.QuadraticSingletons16.valid, Koala6971.Band2327.MainCases.QuadraticSingletons16.priced, Koala6971.Band2327.MainCases.QuadraticSingletons16.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons16.plan, Koala6971.Band2327.RescueData.QuadraticSingletons16.price, Koala6971.Band2327.RescueData.QuadraticSingletons16.sources, Koala6971.Band2327.RescueData.QuadraticSingletons16.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons16.price.fee, .standard⟩
theorem fee_exact : data.fee = 198627718310959167 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons16

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons17
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4392,87,1138,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons17.plan Koala6971.Band2327.RescueData.QuadraticSingletons17.plan Koala6971.Band2327.RescueData.QuadraticSingletons17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 36 36 304541 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons17.plan, Koala6971.Band2327.MainCases.QuadraticSingletons17.price, Koala6971.Band2327.MainCases.QuadraticSingletons17.valid, Koala6971.Band2327.MainCases.QuadraticSingletons17.priced, Koala6971.Band2327.MainCases.QuadraticSingletons17.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons17.plan, Koala6971.Band2327.RescueData.QuadraticSingletons17.price, Koala6971.Band2327.RescueData.QuadraticSingletons17.sources, Koala6971.Band2327.RescueData.QuadraticSingletons17.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons17.price.fee, .standard⟩
theorem fee_exact : data.fee = 198563949750365042 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons17

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons18
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4366,80,1098,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons18.plan Koala6971.Band2327.RescueData.QuadraticSingletons18.plan Koala6971.Band2327.RescueData.QuadraticSingletons18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 37 37 304324 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons18.plan, Koala6971.Band2327.MainCases.QuadraticSingletons18.price, Koala6971.Band2327.MainCases.QuadraticSingletons18.valid, Koala6971.Band2327.MainCases.QuadraticSingletons18.priced, Koala6971.Band2327.MainCases.QuadraticSingletons18.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons18.plan, Koala6971.Band2327.RescueData.QuadraticSingletons18.price, Koala6971.Band2327.RescueData.QuadraticSingletons18.sources, Koala6971.Band2327.RescueData.QuadraticSingletons18.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons18.price.fee, .standard⟩
theorem fee_exact : data.fee = 197284505408829688 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons18

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons19
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4340,80,1062,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons19.plan Koala6971.Band2327.RescueData.QuadraticSingletons19.plan Koala6971.Band2327.RescueData.QuadraticSingletons19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 38 38 304102 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons19.plan, Koala6971.Band2327.MainCases.QuadraticSingletons19.price, Koala6971.Band2327.MainCases.QuadraticSingletons19.valid, Koala6971.Band2327.MainCases.QuadraticSingletons19.priced, Koala6971.Band2327.MainCases.QuadraticSingletons19.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons19.plan, Koala6971.Band2327.RescueData.QuadraticSingletons19.price, Koala6971.Band2327.RescueData.QuadraticSingletons19.sources, Koala6971.Band2327.RescueData.QuadraticSingletons19.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons19.price.fee, .standard⟩
theorem fee_exact : data.fee = 197349760973481709 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons19

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons2
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4856,184,5118,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons2.plan Koala6971.Band2327.RescueData.QuadraticSingletons2.plan Koala6971.Band2327.RescueData.QuadraticSingletons2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 21 21 307072 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons2.plan, Koala6971.Band2327.MainCases.QuadraticSingletons2.price, Koala6971.Band2327.MainCases.QuadraticSingletons2.valid, Koala6971.Band2327.MainCases.QuadraticSingletons2.priced, Koala6971.Band2327.MainCases.QuadraticSingletons2.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons2.plan, Koala6971.Band2327.RescueData.QuadraticSingletons2.price, Koala6971.Band2327.RescueData.QuadraticSingletons2.sources, Koala6971.Band2327.RescueData.QuadraticSingletons2.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons2.price.fee, .standard⟩
theorem fee_exact : data.fee = 233673253252784325 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons2

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons20
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4313,74,1023,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons20.plan Koala6971.Band2327.RescueData.QuadraticSingletons20.plan Koala6971.Band2327.RescueData.QuadraticSingletons20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 39 39 303874 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons20.plan, Koala6971.Band2327.MainCases.QuadraticSingletons20.price, Koala6971.Band2327.MainCases.QuadraticSingletons20.valid, Koala6971.Band2327.MainCases.QuadraticSingletons20.priced, Koala6971.Band2327.MainCases.QuadraticSingletons20.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons20.plan, Koala6971.Band2327.RescueData.QuadraticSingletons20.price, Koala6971.Band2327.RescueData.QuadraticSingletons20.sources, Koala6971.Band2327.RescueData.QuadraticSingletons20.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons20.price.fee, .standard⟩
theorem fee_exact : data.fee = 195896118478806556 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons20

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons21
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4288,69,1007,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons21.plan Koala6971.Band2327.RescueData.QuadraticSingletons21.plan Koala6971.Band2327.RescueData.QuadraticSingletons21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 40 40 303640 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons21.plan, Koala6971.Band2327.MainCases.QuadraticSingletons21.price, Koala6971.Band2327.MainCases.QuadraticSingletons21.valid, Koala6971.Band2327.MainCases.QuadraticSingletons21.priced, Koala6971.Band2327.MainCases.QuadraticSingletons21.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons21.plan, Koala6971.Band2327.RescueData.QuadraticSingletons21.price, Koala6971.Band2327.RescueData.QuadraticSingletons21.sources, Koala6971.Band2327.RescueData.QuadraticSingletons21.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons21.price.fee, .standard⟩
theorem fee_exact : data.fee = 194821913759920814 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons21

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons3
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4983,184,4398,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons3.plan Koala6971.Band2327.RescueData.QuadraticSingletons3.plan Koala6971.Band2327.RescueData.QuadraticSingletons3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 22 22 306945 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons3.plan, Koala6971.Band2327.MainCases.QuadraticSingletons3.price, Koala6971.Band2327.MainCases.QuadraticSingletons3.valid, Koala6971.Band2327.MainCases.QuadraticSingletons3.priced, Koala6971.Band2327.MainCases.QuadraticSingletons3.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons3.plan, Koala6971.Band2327.RescueData.QuadraticSingletons3.price, Koala6971.Band2327.RescueData.QuadraticSingletons3.sources, Koala6971.Band2327.RescueData.QuadraticSingletons3.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons3.price.fee, .standard⟩
theorem fee_exact : data.fee = 229089571504874180 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons3

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons4
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4788,180,3830,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons4.plan Koala6971.Band2327.RescueData.QuadraticSingletons4.plan Koala6971.Band2327.RescueData.QuadraticSingletons4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 23 23 306811 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons4.plan, Koala6971.Band2327.MainCases.QuadraticSingletons4.price, Koala6971.Band2327.MainCases.QuadraticSingletons4.valid, Koala6971.Band2327.MainCases.QuadraticSingletons4.priced, Koala6971.Band2327.MainCases.QuadraticSingletons4.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons4.plan, Koala6971.Band2327.RescueData.QuadraticSingletons4.price, Koala6971.Band2327.RescueData.QuadraticSingletons4.sources, Koala6971.Band2327.RescueData.QuadraticSingletons4.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons4.price.fee, .standard⟩
theorem fee_exact : data.fee = 225098866199149851 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons4

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons5
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4754,180,3490,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons5.plan Koala6971.Band2327.RescueData.QuadraticSingletons5.plan Koala6971.Band2327.RescueData.QuadraticSingletons5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 24 24 306672 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons5.plan, Koala6971.Band2327.MainCases.QuadraticSingletons5.price, Koala6971.Band2327.MainCases.QuadraticSingletons5.valid, Koala6971.Band2327.MainCases.QuadraticSingletons5.priced, Koala6971.Band2327.MainCases.QuadraticSingletons5.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons5.plan, Koala6971.Band2327.RescueData.QuadraticSingletons5.price, Koala6971.Band2327.RescueData.QuadraticSingletons5.sources, Koala6971.Band2327.RescueData.QuadraticSingletons5.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons5.price.fee, .standard⟩
theorem fee_exact : data.fee = 222390793953077881 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons5

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons6
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4721,175,2927,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons6.plan Koala6971.Band2327.RescueData.QuadraticSingletons6.plan Koala6971.Band2327.RescueData.QuadraticSingletons6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 25 25 306527 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons6.plan, Koala6971.Band2327.MainCases.QuadraticSingletons6.price, Koala6971.Band2327.MainCases.QuadraticSingletons6.valid, Koala6971.Band2327.MainCases.QuadraticSingletons6.priced, Koala6971.Band2327.MainCases.QuadraticSingletons6.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons6.plan, Koala6971.Band2327.RescueData.QuadraticSingletons6.price, Koala6971.Band2327.RescueData.QuadraticSingletons6.sources, Koala6971.Band2327.RescueData.QuadraticSingletons6.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons6.price.fee, .standard⟩
theorem fee_exact : data.fee = 218580001781010547 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons6

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons7
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4689,164,2541,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons7.plan Koala6971.Band2327.RescueData.QuadraticSingletons7.plan Koala6971.Band2327.RescueData.QuadraticSingletons7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 26 26 306376 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons7.plan, Koala6971.Band2327.MainCases.QuadraticSingletons7.price, Koala6971.Band2327.MainCases.QuadraticSingletons7.valid, Koala6971.Band2327.MainCases.QuadraticSingletons7.priced, Koala6971.Band2327.MainCases.QuadraticSingletons7.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons7.plan, Koala6971.Band2327.RescueData.QuadraticSingletons7.price, Koala6971.Band2327.RescueData.QuadraticSingletons7.sources, Koala6971.Band2327.RescueData.QuadraticSingletons7.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons7.price.fee, .standard⟩
theorem fee_exact : data.fee = 214879997461904493 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons7

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons8
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4657,156,2371,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons8.plan Koala6971.Band2327.RescueData.QuadraticSingletons8.plan Koala6971.Band2327.RescueData.QuadraticSingletons8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 27 27 306219 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons8.plan, Koala6971.Band2327.MainCases.QuadraticSingletons8.price, Koala6971.Band2327.MainCases.QuadraticSingletons8.valid, Koala6971.Band2327.MainCases.QuadraticSingletons8.priced, Koala6971.Band2327.MainCases.QuadraticSingletons8.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons8.plan, Koala6971.Band2327.RescueData.QuadraticSingletons8.price, Koala6971.Band2327.RescueData.QuadraticSingletons8.sources, Koala6971.Band2327.RescueData.QuadraticSingletons8.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons8.price.fee, .standard⟩
theorem fee_exact : data.fee = 214949512387642019 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons8

namespace Koala6971.Band2327.Early.NearSavedQuadraticSingletons9
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4625,152,2038,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuadraticSingletons9.plan Koala6971.Band2327.RescueData.QuadraticSingletons9.plan Koala6971.Band2327.RescueData.QuadraticSingletons9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 2 28 28 306056 :=
  ⟨Koala6971.Band2327.MainCases.QuadraticSingletons9.plan, Koala6971.Band2327.MainCases.QuadraticSingletons9.price, Koala6971.Band2327.MainCases.QuadraticSingletons9.valid, Koala6971.Band2327.MainCases.QuadraticSingletons9.priced, Koala6971.Band2327.MainCases.QuadraticSingletons9.sources,
   Koala6971.Band2327.RescueData.QuadraticSingletons9.plan, Koala6971.Band2327.RescueData.QuadraticSingletons9.price, Koala6971.Band2327.RescueData.QuadraticSingletons9.sources, Koala6971.Band2327.RescueData.QuadraticSingletons9.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuadraticSingletons9.price.fee, .standard⟩
theorem fee_exact : data.fee = 210971971611733459 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuadraticSingletons9

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons17
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4744,118,2528,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons17.plan Koala6971.Band2327.RescueData.CubicSingletons17.plan Koala6971.Band2327.RescueData.CubicSingletons17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 21 21 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons17.plan, Koala6971.Band2327.MainCases.CubicSingletons17.price, Koala6971.Band2327.MainCases.CubicSingletons17.valid, Koala6971.Band2327.MainCases.CubicSingletons17.priced, Koala6971.Band2327.MainCases.CubicSingletons17.sources,
   Koala6971.Band2327.RescueData.CubicSingletons17.plan, Koala6971.Band2327.RescueData.CubicSingletons17.price, Koala6971.Band2327.RescueData.CubicSingletons17.sources, Koala6971.Band2327.RescueData.CubicSingletons17.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons17.price.fee, .standard⟩
theorem fee_exact : data.fee = 220880220945094181 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons17

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons18
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4713,118,2361,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons18.plan Koala6971.Band2327.RescueData.CubicSingletons18.plan Koala6971.Band2327.RescueData.CubicSingletons18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 22 22 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons18.plan, Koala6971.Band2327.MainCases.CubicSingletons18.price, Koala6971.Band2327.MainCases.CubicSingletons18.valid, Koala6971.Band2327.MainCases.CubicSingletons18.priced, Koala6971.Band2327.MainCases.CubicSingletons18.sources,
   Koala6971.Band2327.RescueData.CubicSingletons18.plan, Koala6971.Band2327.RescueData.CubicSingletons18.price, Koala6971.Band2327.RescueData.CubicSingletons18.sources, Koala6971.Band2327.RescueData.CubicSingletons18.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons18.price.fee, .standard⟩
theorem fee_exact : data.fee = 220191113744557256 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons18

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons19
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4683,118,2161,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons19.plan Koala6971.Band2327.RescueData.CubicSingletons19.plan Koala6971.Band2327.RescueData.CubicSingletons19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 23 23 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons19.plan, Koala6971.Band2327.MainCases.CubicSingletons19.price, Koala6971.Band2327.MainCases.CubicSingletons19.valid, Koala6971.Band2327.MainCases.CubicSingletons19.priced, Koala6971.Band2327.MainCases.CubicSingletons19.sources,
   Koala6971.Band2327.RescueData.CubicSingletons19.plan, Koala6971.Band2327.RescueData.CubicSingletons19.price, Koala6971.Band2327.RescueData.CubicSingletons19.sources, Koala6971.Band2327.RescueData.CubicSingletons19.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons19.price.fee, .standard⟩
theorem fee_exact : data.fee = 217580352178896799 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons19

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons2
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5231,155,6234,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons2.plan Koala6971.Band2327.RescueData.CubicSingletons2.plan Koala6971.Band2327.RescueData.CubicSingletons2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 6 6 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons2.plan, Koala6971.Band2327.MainCases.CubicSingletons2.price, Koala6971.Band2327.MainCases.CubicSingletons2.valid, Koala6971.Band2327.MainCases.CubicSingletons2.priced, Koala6971.Band2327.MainCases.CubicSingletons2.sources,
   Koala6971.Band2327.RescueData.CubicSingletons2.plan, Koala6971.Band2327.RescueData.CubicSingletons2.price, Koala6971.Band2327.RescueData.CubicSingletons2.sources, Koala6971.Band2327.RescueData.CubicSingletons2.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons2.price.fee, .standard⟩
theorem fee_exact : data.fee = 227745153355291984 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons2

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons20
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4653,119,1988,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons20.plan Koala6971.Band2327.RescueData.CubicSingletons20.plan Koala6971.Band2327.RescueData.CubicSingletons20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 24 24 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons20.plan, Koala6971.Band2327.MainCases.CubicSingletons20.price, Koala6971.Band2327.MainCases.CubicSingletons20.valid, Koala6971.Band2327.MainCases.CubicSingletons20.priced, Koala6971.Band2327.MainCases.CubicSingletons20.sources,
   Koala6971.Band2327.RescueData.CubicSingletons20.plan, Koala6971.Band2327.RescueData.CubicSingletons20.price, Koala6971.Band2327.RescueData.CubicSingletons20.sources, Koala6971.Band2327.RescueData.CubicSingletons20.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons20.price.fee, .standard⟩
theorem fee_exact : data.fee = 217856658675692566 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons20

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons21
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4624,119,1879,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons21.plan Koala6971.Band2327.RescueData.CubicSingletons21.plan Koala6971.Band2327.RescueData.CubicSingletons21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 25 25 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons21.plan, Koala6971.Band2327.MainCases.CubicSingletons21.price, Koala6971.Band2327.MainCases.CubicSingletons21.valid, Koala6971.Band2327.MainCases.CubicSingletons21.priced, Koala6971.Band2327.MainCases.CubicSingletons21.sources,
   Koala6971.Band2327.RescueData.CubicSingletons21.plan, Koala6971.Band2327.RescueData.CubicSingletons21.price, Koala6971.Band2327.RescueData.CubicSingletons21.sources, Koala6971.Band2327.RescueData.CubicSingletons21.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons21.price.fee, .standard⟩
theorem fee_exact : data.fee = 215576430124288523 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons21

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons22
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4594,118,1732,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons22.plan Koala6971.Band2327.RescueData.CubicSingletons22.plan Koala6971.Band2327.RescueData.CubicSingletons22.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 26 26 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons22.plan, Koala6971.Band2327.MainCases.CubicSingletons22.price, Koala6971.Band2327.MainCases.CubicSingletons22.valid, Koala6971.Band2327.MainCases.CubicSingletons22.priced, Koala6971.Band2327.MainCases.CubicSingletons22.sources,
   Koala6971.Band2327.RescueData.CubicSingletons22.plan, Koala6971.Band2327.RescueData.CubicSingletons22.price, Koala6971.Band2327.RescueData.CubicSingletons22.sources, Koala6971.Band2327.RescueData.CubicSingletons22.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons22.price.fee, .standard⟩
theorem fee_exact : data.fee = 213733121623385598 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons22

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons23
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4566,116,1593,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons23.plan Koala6971.Band2327.RescueData.CubicSingletons23.plan Koala6971.Band2327.RescueData.CubicSingletons23.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 27 27 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons23.plan, Koala6971.Band2327.MainCases.CubicSingletons23.price, Koala6971.Band2327.MainCases.CubicSingletons23.valid, Koala6971.Band2327.MainCases.CubicSingletons23.priced, Koala6971.Band2327.MainCases.CubicSingletons23.sources,
   Koala6971.Band2327.RescueData.CubicSingletons23.plan, Koala6971.Band2327.RescueData.CubicSingletons23.price, Koala6971.Band2327.RescueData.CubicSingletons23.sources, Koala6971.Band2327.RescueData.CubicSingletons23.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons23.price.fee, .standard⟩
theorem fee_exact : data.fee = 213559909765455223 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons23

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons24
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4538,114,1487,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons24.plan Koala6971.Band2327.RescueData.CubicSingletons24.plan Koala6971.Band2327.RescueData.CubicSingletons24.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 28 28 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons24.plan, Koala6971.Band2327.MainCases.CubicSingletons24.price, Koala6971.Band2327.MainCases.CubicSingletons24.valid, Koala6971.Band2327.MainCases.CubicSingletons24.priced, Koala6971.Band2327.MainCases.CubicSingletons24.sources,
   Koala6971.Band2327.RescueData.CubicSingletons24.plan, Koala6971.Band2327.RescueData.CubicSingletons24.price, Koala6971.Band2327.RescueData.CubicSingletons24.sources, Koala6971.Band2327.RescueData.CubicSingletons24.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons24.price.fee, .standard⟩
theorem fee_exact : data.fee = 212747931740556810 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons24

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons25
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4510,116,1413,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons25.plan Koala6971.Band2327.RescueData.CubicSingletons25.plan Koala6971.Band2327.RescueData.CubicSingletons25.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 29 29 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons25.plan, Koala6971.Band2327.MainCases.CubicSingletons25.price, Koala6971.Band2327.MainCases.CubicSingletons25.valid, Koala6971.Band2327.MainCases.CubicSingletons25.priced, Koala6971.Band2327.MainCases.CubicSingletons25.sources,
   Koala6971.Band2327.RescueData.CubicSingletons25.plan, Koala6971.Band2327.RescueData.CubicSingletons25.price, Koala6971.Band2327.RescueData.CubicSingletons25.sources, Koala6971.Band2327.RescueData.CubicSingletons25.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons25.price.fee, .standard⟩
theorem fee_exact : data.fee = 212217539453693914 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons25

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons26
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4483,107,1358,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons26.plan Koala6971.Band2327.RescueData.CubicSingletons26.plan Koala6971.Band2327.RescueData.CubicSingletons26.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 30 30 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons26.plan, Koala6971.Band2327.MainCases.CubicSingletons26.price, Koala6971.Band2327.MainCases.CubicSingletons26.valid, Koala6971.Band2327.MainCases.CubicSingletons26.priced, Koala6971.Band2327.MainCases.CubicSingletons26.sources,
   Koala6971.Band2327.RescueData.CubicSingletons26.plan, Koala6971.Band2327.RescueData.CubicSingletons26.price, Koala6971.Band2327.RescueData.CubicSingletons26.sources, Koala6971.Band2327.RescueData.CubicSingletons26.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons26.price.fee, .standard⟩
theorem fee_exact : data.fee = 210587113613194770 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons26

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons27
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4456,107,1266,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons27.plan Koala6971.Band2327.RescueData.CubicSingletons27.plan Koala6971.Band2327.RescueData.CubicSingletons27.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 31 31 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons27.plan, Koala6971.Band2327.MainCases.CubicSingletons27.price, Koala6971.Band2327.MainCases.CubicSingletons27.valid, Koala6971.Band2327.MainCases.CubicSingletons27.priced, Koala6971.Band2327.MainCases.CubicSingletons27.sources,
   Koala6971.Band2327.RescueData.CubicSingletons27.plan, Koala6971.Band2327.RescueData.CubicSingletons27.price, Koala6971.Band2327.RescueData.CubicSingletons27.sources, Koala6971.Band2327.RescueData.CubicSingletons27.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons27.price.fee, .standard⟩
theorem fee_exact : data.fee = 210935265785692637 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons27

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons28
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4429,103,1197,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons28.plan Koala6971.Band2327.RescueData.CubicSingletons28.plan Koala6971.Band2327.RescueData.CubicSingletons28.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 32 32 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons28.plan, Koala6971.Band2327.MainCases.CubicSingletons28.price, Koala6971.Band2327.MainCases.CubicSingletons28.valid, Koala6971.Band2327.MainCases.CubicSingletons28.priced, Koala6971.Band2327.MainCases.CubicSingletons28.sources,
   Koala6971.Band2327.RescueData.CubicSingletons28.plan, Koala6971.Band2327.RescueData.CubicSingletons28.price, Koala6971.Band2327.RescueData.CubicSingletons28.sources, Koala6971.Band2327.RescueData.CubicSingletons28.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons28.price.fee, .standard⟩
theorem fee_exact : data.fee = 210454937527024261 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons28

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons29
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4404,97,1150,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons29.plan Koala6971.Band2327.RescueData.CubicSingletons29.plan Koala6971.Band2327.RescueData.CubicSingletons29.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 33 33 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons29.plan, Koala6971.Band2327.MainCases.CubicSingletons29.price, Koala6971.Band2327.MainCases.CubicSingletons29.valid, Koala6971.Band2327.MainCases.CubicSingletons29.priced, Koala6971.Band2327.MainCases.CubicSingletons29.sources,
   Koala6971.Band2327.RescueData.CubicSingletons29.plan, Koala6971.Band2327.RescueData.CubicSingletons29.price, Koala6971.Band2327.RescueData.CubicSingletons29.sources, Koala6971.Band2327.RescueData.CubicSingletons29.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons29.price.fee, .standard⟩
theorem fee_exact : data.fee = 209619799743381332 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons29

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons3
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5197,156,6090,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons3.plan Koala6971.Band2327.RescueData.CubicSingletons3.plan Koala6971.Band2327.RescueData.CubicSingletons3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 7 7 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons3.plan, Koala6971.Band2327.MainCases.CubicSingletons3.price, Koala6971.Band2327.MainCases.CubicSingletons3.valid, Koala6971.Band2327.MainCases.CubicSingletons3.priced, Koala6971.Band2327.MainCases.CubicSingletons3.sources,
   Koala6971.Band2327.RescueData.CubicSingletons3.plan, Koala6971.Band2327.RescueData.CubicSingletons3.price, Koala6971.Band2327.RescueData.CubicSingletons3.sources, Koala6971.Band2327.RescueData.CubicSingletons3.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons3.price.fee, .standard⟩
theorem fee_exact : data.fee = 229773647235362946 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons3

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons30
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4379,94,1094,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons30.plan Koala6971.Band2327.RescueData.CubicSingletons30.plan Koala6971.Band2327.RescueData.CubicSingletons30.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 34 34 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons30.plan, Koala6971.Band2327.MainCases.CubicSingletons30.price, Koala6971.Band2327.MainCases.CubicSingletons30.valid, Koala6971.Band2327.MainCases.CubicSingletons30.priced, Koala6971.Band2327.MainCases.CubicSingletons30.sources,
   Koala6971.Band2327.RescueData.CubicSingletons30.plan, Koala6971.Band2327.RescueData.CubicSingletons30.price, Koala6971.Band2327.RescueData.CubicSingletons30.sources, Koala6971.Band2327.RescueData.CubicSingletons30.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons30.price.fee, .standard⟩
theorem fee_exact : data.fee = 207751845058885293 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons30

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons31
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4354,88,1069,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons31.plan Koala6971.Band2327.RescueData.CubicSingletons31.plan Koala6971.Band2327.RescueData.CubicSingletons31.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 35 35 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons31.plan, Koala6971.Band2327.MainCases.CubicSingletons31.price, Koala6971.Band2327.MainCases.CubicSingletons31.valid, Koala6971.Band2327.MainCases.CubicSingletons31.priced, Koala6971.Band2327.MainCases.CubicSingletons31.sources,
   Koala6971.Band2327.RescueData.CubicSingletons31.plan, Koala6971.Band2327.RescueData.CubicSingletons31.price, Koala6971.Band2327.RescueData.CubicSingletons31.sources, Koala6971.Band2327.RescueData.CubicSingletons31.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons31.price.fee, .standard⟩
theorem fee_exact : data.fee = 207254633057122873 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons31

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons32
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,4328,88,1026,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons32.plan Koala6971.Band2327.RescueData.CubicSingletons32.plan Koala6971.Band2327.RescueData.CubicSingletons32.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 36 36 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons32.plan, Koala6971.Band2327.MainCases.CubicSingletons32.price, Koala6971.Band2327.MainCases.CubicSingletons32.valid, Koala6971.Band2327.MainCases.CubicSingletons32.priced, Koala6971.Band2327.MainCases.CubicSingletons32.sources,
   Koala6971.Band2327.RescueData.CubicSingletons32.plan, Koala6971.Band2327.RescueData.CubicSingletons32.price, Koala6971.Band2327.RescueData.CubicSingletons32.sources, Koala6971.Band2327.RescueData.CubicSingletons32.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons32.price.fee, .standard⟩
theorem fee_exact : data.fee = 205498280060353204 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons32

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons33
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4304,81,983,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons33.plan Koala6971.Band2327.RescueData.CubicSingletons33.plan Koala6971.Band2327.RescueData.CubicSingletons33.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 37 37 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons33.plan, Koala6971.Band2327.MainCases.CubicSingletons33.price, Koala6971.Band2327.MainCases.CubicSingletons33.valid, Koala6971.Band2327.MainCases.CubicSingletons33.priced, Koala6971.Band2327.MainCases.CubicSingletons33.sources,
   Koala6971.Band2327.RescueData.CubicSingletons33.plan, Koala6971.Band2327.RescueData.CubicSingletons33.price, Koala6971.Band2327.RescueData.CubicSingletons33.sources, Koala6971.Band2327.RescueData.CubicSingletons33.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons33.price.fee, .standard⟩
theorem fee_exact : data.fee = 205422632103614740 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons33

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons34
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨339,4280,80,947,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons34.plan Koala6971.Band2327.RescueData.CubicSingletons34.plan Koala6971.Band2327.RescueData.CubicSingletons34.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 38 38 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons34.plan, Koala6971.Band2327.MainCases.CubicSingletons34.price, Koala6971.Band2327.MainCases.CubicSingletons34.valid, Koala6971.Band2327.MainCases.CubicSingletons34.priced, Koala6971.Band2327.MainCases.CubicSingletons34.sources,
   Koala6971.Band2327.RescueData.CubicSingletons34.plan, Koala6971.Band2327.RescueData.CubicSingletons34.price, Koala6971.Band2327.RescueData.CubicSingletons34.sources, Koala6971.Band2327.RescueData.CubicSingletons34.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons34.price.fee, .standard⟩
theorem fee_exact : data.fee = 203343381039078276 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons34

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons35
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4256,78,924,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons35.plan Koala6971.Band2327.RescueData.CubicSingletons35.plan Koala6971.Band2327.RescueData.CubicSingletons35.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 39 39 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons35.plan, Koala6971.Band2327.MainCases.CubicSingletons35.price, Koala6971.Band2327.MainCases.CubicSingletons35.valid, Koala6971.Band2327.MainCases.CubicSingletons35.priced, Koala6971.Band2327.MainCases.CubicSingletons35.sources,
   Koala6971.Band2327.RescueData.CubicSingletons35.plan, Koala6971.Band2327.RescueData.CubicSingletons35.price, Koala6971.Band2327.RescueData.CubicSingletons35.sources, Koala6971.Band2327.RescueData.CubicSingletons35.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons35.price.fee, .standard⟩
theorem fee_exact : data.fee = 204716487000904273 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons35

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons36
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4234,73,924,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons36.plan Koala6971.Band2327.RescueData.CubicSingletons36.plan Koala6971.Band2327.RescueData.CubicSingletons36.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 40 40 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons36.plan, Koala6971.Band2327.MainCases.CubicSingletons36.price, Koala6971.Band2327.MainCases.CubicSingletons36.valid, Koala6971.Band2327.MainCases.CubicSingletons36.priced, Koala6971.Band2327.MainCases.CubicSingletons36.sources,
   Koala6971.Band2327.RescueData.CubicSingletons36.plan, Koala6971.Band2327.RescueData.CubicSingletons36.price, Koala6971.Band2327.RescueData.CubicSingletons36.sources, Koala6971.Band2327.RescueData.CubicSingletons36.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons36.price.fee, .standard⟩
theorem fee_exact : data.fee = 204143587662813696 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons36

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons4
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5163,157,5444,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons4.plan Koala6971.Band2327.RescueData.CubicSingletons4.plan Koala6971.Band2327.RescueData.CubicSingletons4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 8 8 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons4.plan, Koala6971.Band2327.MainCases.CubicSingletons4.price, Koala6971.Band2327.MainCases.CubicSingletons4.valid, Koala6971.Band2327.MainCases.CubicSingletons4.priced, Koala6971.Band2327.MainCases.CubicSingletons4.sources,
   Koala6971.Band2327.RescueData.CubicSingletons4.plan, Koala6971.Band2327.RescueData.CubicSingletons4.price, Koala6971.Band2327.RescueData.CubicSingletons4.sources, Koala6971.Band2327.RescueData.CubicSingletons4.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons4.price.fee, .standard⟩
theorem fee_exact : data.fee = 229529462781908908 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons4

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons5
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5129,145,5546,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons5.plan Koala6971.Band2327.RescueData.CubicSingletons5.plan Koala6971.Band2327.RescueData.CubicSingletons5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 9 9 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons5.plan, Koala6971.Band2327.MainCases.CubicSingletons5.price, Koala6971.Band2327.MainCases.CubicSingletons5.valid, Koala6971.Band2327.MainCases.CubicSingletons5.priced, Koala6971.Band2327.MainCases.CubicSingletons5.sources,
   Koala6971.Band2327.RescueData.CubicSingletons5.plan, Koala6971.Band2327.RescueData.CubicSingletons5.price, Koala6971.Band2327.RescueData.CubicSingletons5.sources, Koala6971.Band2327.RescueData.CubicSingletons5.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons5.price.fee, .standard⟩
theorem fee_exact : data.fee = 230348210796078655 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons5

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons6
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨337,5102,132,4956,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons6.plan Koala6971.Band2327.RescueData.CubicSingletons6.plan Koala6971.Band2327.RescueData.CubicSingletons6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 10 10 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons6.plan, Koala6971.Band2327.MainCases.CubicSingletons6.price, Koala6971.Band2327.MainCases.CubicSingletons6.valid, Koala6971.Band2327.MainCases.CubicSingletons6.priced, Koala6971.Band2327.MainCases.CubicSingletons6.sources,
   Koala6971.Band2327.RescueData.CubicSingletons6.plan, Koala6971.Band2327.RescueData.CubicSingletons6.price, Koala6971.Band2327.RescueData.CubicSingletons6.sources, Koala6971.Band2327.RescueData.CubicSingletons6.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons6.price.fee, .standard⟩
theorem fee_exact : data.fee = 228359311379721772 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons6

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons7
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5069,124,5009,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons7.plan Koala6971.Band2327.RescueData.CubicSingletons7.plan Koala6971.Band2327.RescueData.CubicSingletons7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 11 11 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons7.plan, Koala6971.Band2327.MainCases.CubicSingletons7.price, Koala6971.Band2327.MainCases.CubicSingletons7.valid, Koala6971.Band2327.MainCases.CubicSingletons7.priced, Koala6971.Band2327.MainCases.CubicSingletons7.sources,
   Koala6971.Band2327.RescueData.CubicSingletons7.plan, Koala6971.Band2327.RescueData.CubicSingletons7.price, Koala6971.Band2327.RescueData.CubicSingletons7.sources, Koala6971.Band2327.RescueData.CubicSingletons7.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons7.price.fee, .standard⟩
theorem fee_exact : data.fee = 232263518655956976 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons7

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons8
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5035,132,4511,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons8.plan Koala6971.Band2327.RescueData.CubicSingletons8.plan Koala6971.Band2327.RescueData.CubicSingletons8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 12 12 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons8.plan, Koala6971.Band2327.MainCases.CubicSingletons8.price, Koala6971.Band2327.MainCases.CubicSingletons8.valid, Koala6971.Band2327.MainCases.CubicSingletons8.priced, Koala6971.Band2327.MainCases.CubicSingletons8.sources,
   Koala6971.Band2327.RescueData.CubicSingletons8.plan, Koala6971.Band2327.RescueData.CubicSingletons8.price, Koala6971.Band2327.RescueData.CubicSingletons8.sources, Koala6971.Band2327.RescueData.CubicSingletons8.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons8.price.fee, .standard⟩
theorem fee_exact : data.fee = 231364906835430957 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons8

namespace Koala6971.Band2327.Early.NearSavedCubicSingletons9
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,5001,132,4388,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.CubicSingletons9.plan Koala6971.Band2327.RescueData.CubicSingletons9.plan Koala6971.Band2327.RescueData.CubicSingletons9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 13 13 385913 :=
  ⟨Koala6971.Band2327.MainCases.CubicSingletons9.plan, Koala6971.Band2327.MainCases.CubicSingletons9.price, Koala6971.Band2327.MainCases.CubicSingletons9.valid, Koala6971.Band2327.MainCases.CubicSingletons9.priced, Koala6971.Band2327.MainCases.CubicSingletons9.sources,
   Koala6971.Band2327.RescueData.CubicSingletons9.plan, Koala6971.Band2327.RescueData.CubicSingletons9.price, Koala6971.Band2327.RescueData.CubicSingletons9.sources, Koala6971.Band2327.RescueData.CubicSingletons9.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.CubicSingletons9.price.fee, .standard⟩
theorem fee_exact : data.fee = 231895314335416944 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedCubicSingletons9

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases0
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,5505,223,7793,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases0.plan Koala6971.Band2327.RescueData.HigherHelperCases0.plan Koala6971.Band2327.RescueData.HigherHelperCases0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 1 1 385913 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases0.plan, Koala6971.Band2327.MainCases.HigherHelperCases0.price, Koala6971.Band2327.MainCases.HigherHelperCases0.valid, Koala6971.Band2327.MainCases.HigherHelperCases0.priced, Koala6971.Band2327.MainCases.HigherHelperCases0.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases0.plan, Koala6971.Band2327.RescueData.HigherHelperCases0.price, Koala6971.Band2327.RescueData.HigherHelperCases0.sources, Koala6971.Band2327.RescueData.HigherHelperCases0.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases0.price.fee, .standard⟩
theorem fee_exact : data.fee = 217345414458082900 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases0

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases1
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,5469,179,7490,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases1.plan Koala6971.Band2327.RescueData.HigherHelperCases1.plan Koala6971.Band2327.RescueData.HigherHelperCases1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 3 2 3 385913 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases1.plan, Koala6971.Band2327.MainCases.HigherHelperCases1.price, Koala6971.Band2327.MainCases.HigherHelperCases1.valid, Koala6971.Band2327.MainCases.HigherHelperCases1.priced, Koala6971.Band2327.MainCases.HigherHelperCases1.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases1.plan, Koala6971.Band2327.RescueData.HigherHelperCases1.price, Koala6971.Band2327.RescueData.HigherHelperCases1.sources, Koala6971.Band2327.RescueData.HigherHelperCases1.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases1.price.fee, .standard⟩
theorem fee_exact : data.fee = 225255072893295623 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases1

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases2
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,5342,143,2495,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases2.plan Koala6971.Band2327.RescueData.HigherHelperCases2.plan Koala6971.Band2327.RescueData.HigherHelperCases2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 1 1 514551 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases2.plan, Koala6971.Band2327.MainCases.HigherHelperCases2.price, Koala6971.Band2327.MainCases.HigherHelperCases2.valid, Koala6971.Band2327.MainCases.HigherHelperCases2.priced, Koala6971.Band2327.MainCases.HigherHelperCases2.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases2.plan, Koala6971.Band2327.RescueData.HigherHelperCases2.price, Koala6971.Band2327.RescueData.HigherHelperCases2.sources, Koala6971.Band2327.RescueData.HigherHelperCases2.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases2.price.fee, .standard⟩
theorem fee_exact : data.fee = 202829172863504298 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases2

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases3
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,5311,122,2445,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases3.plan Koala6971.Band2327.RescueData.HigherHelperCases3.plan Koala6971.Band2327.RescueData.HigherHelperCases3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 2 3 514551 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases3.plan, Koala6971.Band2327.MainCases.HigherHelperCases3.price, Koala6971.Band2327.MainCases.HigherHelperCases3.valid, Koala6971.Band2327.MainCases.HigherHelperCases3.priced, Koala6971.Band2327.MainCases.HigherHelperCases3.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases3.plan, Koala6971.Band2327.RescueData.HigherHelperCases3.price, Koala6971.Band2327.RescueData.HigherHelperCases3.sources, Koala6971.Band2327.RescueData.HigherHelperCases3.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases3.price.fee, .standard⟩
theorem fee_exact : data.fee = 206107017690550544 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases3

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases4
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,5251,86,2456,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases4.plan Koala6971.Band2327.RescueData.HigherHelperCases4.plan Koala6971.Band2327.RescueData.HigherHelperCases4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 4 8 514551 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases4.plan, Koala6971.Band2327.MainCases.HigherHelperCases4.price, Koala6971.Band2327.MainCases.HigherHelperCases4.valid, Koala6971.Band2327.MainCases.HigherHelperCases4.priced, Koala6971.Band2327.MainCases.HigherHelperCases4.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases4.plan, Koala6971.Band2327.RescueData.HigherHelperCases4.price, Koala6971.Band2327.RescueData.HigherHelperCases4.sources, Koala6971.Band2327.RescueData.HigherHelperCases4.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases4.price.fee, .standard⟩
theorem fee_exact : data.fee = 216716251139344913 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases4

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases5
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,5103,86,2109,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases5.plan Koala6971.Band2327.RescueData.HigherHelperCases5.plan Koala6971.Band2327.RescueData.HigherHelperCases5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 9 15 514551 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases5.plan, Koala6971.Band2327.MainCases.HigherHelperCases5.price, Koala6971.Band2327.MainCases.HigherHelperCases5.valid, Koala6971.Band2327.MainCases.HigherHelperCases5.priced, Koala6971.Band2327.MainCases.HigherHelperCases5.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases5.plan, Koala6971.Band2327.RescueData.HigherHelperCases5.price, Koala6971.Band2327.RescueData.HigherHelperCases5.sources, Koala6971.Band2327.RescueData.HigherHelperCases5.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases5.price.fee, .standard⟩
theorem fee_exact : data.fee = 224553210846127685 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases5

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases6
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4894,79,1745,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases6.plan Koala6971.Band2327.RescueData.HigherHelperCases6.plan Koala6971.Band2327.RescueData.HigherHelperCases6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 16 25 514551 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases6.plan, Koala6971.Band2327.MainCases.HigherHelperCases6.price, Koala6971.Band2327.MainCases.HigherHelperCases6.valid, Koala6971.Band2327.MainCases.HigherHelperCases6.priced, Koala6971.Band2327.MainCases.HigherHelperCases6.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases6.plan, Koala6971.Band2327.RescueData.HigherHelperCases6.price, Koala6971.Band2327.RescueData.HigherHelperCases6.sources, Koala6971.Band2327.RescueData.HigherHelperCases6.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases6.price.fee, .standard⟩
theorem fee_exact : data.fee = 234173430606541160 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases6

namespace Koala6971.Band2327.Early.NearSavedQuarticIntervals0
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4478,79,1166,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuarticIntervals0.plan Koala6971.Band2327.RescueData.QuarticIntervals0.plan Koala6971.Band2327.RescueData.QuarticIntervals0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 26 29 514551 :=
  ⟨Koala6971.Band2327.MainCases.QuarticIntervals0.plan, Koala6971.Band2327.MainCases.QuarticIntervals0.price, Koala6971.Band2327.MainCases.QuarticIntervals0.valid, Koala6971.Band2327.MainCases.QuarticIntervals0.priced, Koala6971.Band2327.MainCases.QuarticIntervals0.sources,
   Koala6971.Band2327.RescueData.QuarticIntervals0.plan, Koala6971.Band2327.RescueData.QuarticIntervals0.price, Koala6971.Band2327.RescueData.QuarticIntervals0.sources, Koala6971.Band2327.RescueData.QuarticIntervals0.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuarticIntervals0.price.fee, .standard⟩
theorem fee_exact : data.fee = 213216690485274937 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuarticIntervals0

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases10
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4839,66,1154,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases10.plan Koala6971.Band2327.RescueData.HigherHelperCases10.plan Koala6971.Band2327.RescueData.HigherHelperCases10.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 5 9 15 643189 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases10.plan, Koala6971.Band2327.MainCases.HigherHelperCases10.price, Koala6971.Band2327.MainCases.HigherHelperCases10.valid, Koala6971.Band2327.MainCases.HigherHelperCases10.priced, Koala6971.Band2327.MainCases.HigherHelperCases10.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases10.plan, Koala6971.Band2327.RescueData.HigherHelperCases10.price, Koala6971.Band2327.RescueData.HigherHelperCases10.sources, Koala6971.Band2327.RescueData.HigherHelperCases10.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases10.price.fee, .standard⟩
theorem fee_exact : data.fee = 209540467084359288 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases10

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases11
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4611,66,1076,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases11.plan Koala6971.Band2327.RescueData.HigherHelperCases11.plan Koala6971.Band2327.RescueData.HigherHelperCases11.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 5 16 25 643189 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases11.plan, Koala6971.Band2327.MainCases.HigherHelperCases11.price, Koala6971.Band2327.MainCases.HigherHelperCases11.valid, Koala6971.Band2327.MainCases.HigherHelperCases11.priced, Koala6971.Band2327.MainCases.HigherHelperCases11.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases11.plan, Koala6971.Band2327.RescueData.HigherHelperCases11.price, Koala6971.Band2327.RescueData.HigherHelperCases11.sources, Koala6971.Band2327.RescueData.HigherHelperCases11.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases11.price.fee, .standard⟩
theorem fee_exact : data.fee = 215325796155064351 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases11

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases12
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4865,96,771,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases12.plan Koala6971.Band2327.RescueData.HigherHelperCases12.plan Koala6971.Band2327.RescueData.HigherHelperCases12.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 6 1 1 771827 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases12.plan, Koala6971.Band2327.MainCases.HigherHelperCases12.price, Koala6971.Band2327.MainCases.HigherHelperCases12.valid, Koala6971.Band2327.MainCases.HigherHelperCases12.priced, Koala6971.Band2327.MainCases.HigherHelperCases12.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases12.plan, Koala6971.Band2327.RescueData.HigherHelperCases12.price, Koala6971.Band2327.RescueData.HigherHelperCases12.sources, Koala6971.Band2327.RescueData.HigherHelperCases12.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases12.price.fee, .standard⟩
theorem fee_exact : data.fee = 187601141546081636 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases12

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases13
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4926,69,784,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases13.plan Koala6971.Band2327.RescueData.HigherHelperCases13.plan Koala6971.Band2327.RescueData.HigherHelperCases13.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 6 2 3 771827 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases13.plan, Koala6971.Band2327.MainCases.HigherHelperCases13.price, Koala6971.Band2327.MainCases.HigherHelperCases13.valid, Koala6971.Band2327.MainCases.HigherHelperCases13.priced, Koala6971.Band2327.MainCases.HigherHelperCases13.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases13.plan, Koala6971.Band2327.RescueData.HigherHelperCases13.price, Koala6971.Band2327.RescueData.HigherHelperCases13.sources, Koala6971.Band2327.RescueData.HigherHelperCases13.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases13.price.fee, .standard⟩
theorem fee_exact : data.fee = 188783113525139965 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases13

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases14
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4881,64,807,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases14.plan Koala6971.Band2327.RescueData.HigherHelperCases14.plan Koala6971.Band2327.RescueData.HigherHelperCases14.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 6 4 8 771827 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases14.plan, Koala6971.Band2327.MainCases.HigherHelperCases14.price, Koala6971.Band2327.MainCases.HigherHelperCases14.valid, Koala6971.Band2327.MainCases.HigherHelperCases14.priced, Koala6971.Band2327.MainCases.HigherHelperCases14.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases14.plan, Koala6971.Band2327.RescueData.HigherHelperCases14.price, Koala6971.Band2327.RescueData.HigherHelperCases14.sources, Koala6971.Band2327.RescueData.HigherHelperCases14.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases14.price.fee, .standard⟩
theorem fee_exact : data.fee = 195328016435473843 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases14

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases15
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4632,58,817,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases15.plan Koala6971.Band2327.RescueData.HigherHelperCases15.plan Koala6971.Band2327.RescueData.HigherHelperCases15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 6 9 15 771827 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases15.plan, Koala6971.Band2327.MainCases.HigherHelperCases15.price, Koala6971.Band2327.MainCases.HigherHelperCases15.valid, Koala6971.Band2327.MainCases.HigherHelperCases15.priced, Koala6971.Band2327.MainCases.HigherHelperCases15.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases15.plan, Koala6971.Band2327.RescueData.HigherHelperCases15.price, Koala6971.Band2327.RescueData.HigherHelperCases15.sources, Koala6971.Band2327.RescueData.HigherHelperCases15.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases15.price.fee, .standard⟩
theorem fee_exact : data.fee = 197197352446094403 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases15

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases16
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4487,57,795,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases16.plan Koala6971.Band2327.RescueData.HigherHelperCases16.plan Koala6971.Band2327.RescueData.HigherHelperCases16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 6 16 25 771827 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases16.plan, Koala6971.Band2327.MainCases.HigherHelperCases16.price, Koala6971.Band2327.MainCases.HigherHelperCases16.valid, Koala6971.Band2327.MainCases.HigherHelperCases16.priced, Koala6971.Band2327.MainCases.HigherHelperCases16.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases16.plan, Koala6971.Band2327.RescueData.HigherHelperCases16.price, Koala6971.Band2327.RescueData.HigherHelperCases16.sources, Koala6971.Band2327.RescueData.HigherHelperCases16.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases16.price.fee, .standard⟩
theorem fee_exact : data.fee = 210213482700895251 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases16

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases17
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4650,93,544,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases17.plan Koala6971.Band2327.RescueData.HigherHelperCases17.plan Koala6971.Band2327.RescueData.HigherHelperCases17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 7 1 1 900465 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases17.plan, Koala6971.Band2327.MainCases.HigherHelperCases17.price, Koala6971.Band2327.MainCases.HigherHelperCases17.valid, Koala6971.Band2327.MainCases.HigherHelperCases17.priced, Koala6971.Band2327.MainCases.HigherHelperCases17.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases17.plan, Koala6971.Band2327.RescueData.HigherHelperCases17.price, Koala6971.Band2327.RescueData.HigherHelperCases17.sources, Koala6971.Band2327.RescueData.HigherHelperCases17.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases17.price.fee, .standard⟩
theorem fee_exact : data.fee = 177809029624239400 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases17

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases18
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4631,65,560,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases18.plan Koala6971.Band2327.RescueData.HigherHelperCases18.plan Koala6971.Band2327.RescueData.HigherHelperCases18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 7 2 3 900465 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases18.plan, Koala6971.Band2327.MainCases.HigherHelperCases18.price, Koala6971.Band2327.MainCases.HigherHelperCases18.valid, Koala6971.Band2327.MainCases.HigherHelperCases18.priced, Koala6971.Band2327.MainCases.HigherHelperCases18.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases18.plan, Koala6971.Band2327.RescueData.HigherHelperCases18.price, Koala6971.Band2327.RescueData.HigherHelperCases18.sources, Koala6971.Band2327.RescueData.HigherHelperCases18.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases18.price.fee, .standard⟩
theorem fee_exact : data.fee = 179384372118244824 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases18

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases19
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4593,57,603,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases19.plan Koala6971.Band2327.RescueData.HigherHelperCases19.plan Koala6971.Band2327.RescueData.HigherHelperCases19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 7 4 8 900465 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases19.plan, Koala6971.Band2327.MainCases.HigherHelperCases19.price, Koala6971.Band2327.MainCases.HigherHelperCases19.valid, Koala6971.Band2327.MainCases.HigherHelperCases19.priced, Koala6971.Band2327.MainCases.HigherHelperCases19.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases19.plan, Koala6971.Band2327.RescueData.HigherHelperCases19.price, Koala6971.Band2327.RescueData.HigherHelperCases19.sources, Koala6971.Band2327.RescueData.HigherHelperCases19.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases19.price.fee, .standard⟩
theorem fee_exact : data.fee = 184588597549194501 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases19

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases20
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4501,52,620,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases20.plan Koala6971.Band2327.RescueData.HigherHelperCases20.plan Koala6971.Band2327.RescueData.HigherHelperCases20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 7 9 15 900465 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases20.plan, Koala6971.Band2327.MainCases.HigherHelperCases20.price, Koala6971.Band2327.MainCases.HigherHelperCases20.valid, Koala6971.Band2327.MainCases.HigherHelperCases20.priced, Koala6971.Band2327.MainCases.HigherHelperCases20.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases20.plan, Koala6971.Band2327.RescueData.HigherHelperCases20.price, Koala6971.Band2327.RescueData.HigherHelperCases20.sources, Koala6971.Band2327.RescueData.HigherHelperCases20.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases20.price.fee, .standard⟩
theorem fee_exact : data.fee = 191031363211402798 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases20

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases21
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4438,55,642,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases21.plan Koala6971.Band2327.RescueData.HigherHelperCases21.plan Koala6971.Band2327.RescueData.HigherHelperCases21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 7 16 25 900465 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases21.plan, Koala6971.Band2327.MainCases.HigherHelperCases21.price, Koala6971.Band2327.MainCases.HigherHelperCases21.valid, Koala6971.Band2327.MainCases.HigherHelperCases21.priced, Koala6971.Band2327.MainCases.HigherHelperCases21.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases21.plan, Koala6971.Band2327.RescueData.HigherHelperCases21.price, Koala6971.Band2327.RescueData.HigherHelperCases21.sources, Koala6971.Band2327.RescueData.HigherHelperCases21.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases21.price.fee, .standard⟩
theorem fee_exact : data.fee = 204466401702408039 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases21

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases22
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4345,52,698,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases22.plan Koala6971.Band2327.RescueData.HigherHelperCases22.plan Koala6971.Band2327.RescueData.HigherHelperCases22.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 7 26 40 900465 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases22.plan, Koala6971.Band2327.MainCases.HigherHelperCases22.price, Koala6971.Band2327.MainCases.HigherHelperCases22.valid, Koala6971.Band2327.MainCases.HigherHelperCases22.priced, Koala6971.Band2327.MainCases.HigherHelperCases22.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases22.plan, Koala6971.Band2327.RescueData.HigherHelperCases22.price, Koala6971.Band2327.RescueData.HigherHelperCases22.sources, Koala6971.Band2327.RescueData.HigherHelperCases22.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases22.price.fee, .standard⟩
theorem fee_exact : data.fee = 227580130080000556 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases22

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases7
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,5135,113,1262,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases7.plan Koala6971.Band2327.RescueData.HigherHelperCases7.plan Koala6971.Band2327.RescueData.HigherHelperCases7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 5 1 1 643189 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases7.plan, Koala6971.Band2327.MainCases.HigherHelperCases7.price, Koala6971.Band2327.MainCases.HigherHelperCases7.valid, Koala6971.Band2327.MainCases.HigherHelperCases7.priced, Koala6971.Band2327.MainCases.HigherHelperCases7.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases7.plan, Koala6971.Band2327.RescueData.HigherHelperCases7.price, Koala6971.Band2327.RescueData.HigherHelperCases7.sources, Koala6971.Band2327.RescueData.HigherHelperCases7.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases7.price.fee, .standard⟩
theorem fee_exact : data.fee = 194485355520419361 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases7

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases8
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,5109,83,1245,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases8.plan Koala6971.Band2327.RescueData.HigherHelperCases8.plan Koala6971.Band2327.RescueData.HigherHelperCases8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 5 2 3 643189 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases8.plan, Koala6971.Band2327.MainCases.HigherHelperCases8.price, Koala6971.Band2327.MainCases.HigherHelperCases8.valid, Koala6971.Band2327.MainCases.HigherHelperCases8.priced, Koala6971.Band2327.MainCases.HigherHelperCases8.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases8.plan, Koala6971.Band2327.RescueData.HigherHelperCases8.price, Koala6971.Band2327.RescueData.HigherHelperCases8.sources, Koala6971.Band2327.RescueData.HigherHelperCases8.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases8.price.fee, .standard⟩
theorem fee_exact : data.fee = 196003329868623753 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases8

namespace Koala6971.Band2327.Early.NearSavedHigherHelperCases9
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4967,75,1217,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.HigherHelperCases9.plan Koala6971.Band2327.RescueData.HigherHelperCases9.plan Koala6971.Band2327.RescueData.HigherHelperCases9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 5 4 8 643189 :=
  ⟨Koala6971.Band2327.MainCases.HigherHelperCases9.plan, Koala6971.Band2327.MainCases.HigherHelperCases9.price, Koala6971.Band2327.MainCases.HigherHelperCases9.valid, Koala6971.Band2327.MainCases.HigherHelperCases9.priced, Koala6971.Band2327.MainCases.HigherHelperCases9.sources,
   Koala6971.Band2327.RescueData.HigherHelperCases9.plan, Koala6971.Band2327.RescueData.HigherHelperCases9.price, Koala6971.Band2327.RescueData.HigherHelperCases9.sources, Koala6971.Band2327.RescueData.HigherHelperCases9.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.HigherHelperCases9.price.fee, .standard⟩
theorem fee_exact : data.fee = 202881182659255378 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedHigherHelperCases9

namespace Koala6971.Band2327.Early.NearSavedMarkedExitCandidates0
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4425,57,815,true⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.MarkedExitCandidates0.plan Koala6971.Band2327.RescueData.MarkedExitCandidates0.plan Koala6971.Band2327.RescueData.MarkedExitCandidates0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro _; exact ⟨by decide, by decide⟩
def data : NearCase 6 26 40 771827 :=
  ⟨Koala6971.Band2327.MainCases.MarkedExitCandidates0.plan, Koala6971.Band2327.MainCases.MarkedExitCandidates0.price, Koala6971.Band2327.MainCases.MarkedExitCandidates0.valid, Koala6971.Band2327.MainCases.MarkedExitCandidates0.priced, Koala6971.Band2327.MainCases.MarkedExitCandidates0.sources,
   Koala6971.Band2327.RescueData.MarkedExitCandidates0.plan, Koala6971.Band2327.RescueData.MarkedExitCandidates0.price, Koala6971.Band2327.RescueData.MarkedExitCandidates0.sources, Koala6971.Band2327.RescueData.MarkedExitCandidates0.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.MarkedExitCandidates0.price.fee, .standard⟩
theorem fee_exact : data.fee = 221527228811491033 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedMarkedExitCandidates0

namespace Koala6971.Band2327.Early.NearSavedMarkedExitCandidates1
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4059,58,772,true⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.MarkedExitCandidates1.plan Koala6971.Band2327.RescueData.MarkedExitCandidates1.plan Koala6971.Band2327.RescueData.MarkedExitCandidates1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro _; exact ⟨by decide, by decide⟩
def data : NearCase 6 41 56 771827 :=
  ⟨Koala6971.Band2327.MainCases.MarkedExitCandidates1.plan, Koala6971.Band2327.MainCases.MarkedExitCandidates1.price, Koala6971.Band2327.MainCases.MarkedExitCandidates1.valid, Koala6971.Band2327.MainCases.MarkedExitCandidates1.priced, Koala6971.Band2327.MainCases.MarkedExitCandidates1.sources,
   Koala6971.Band2327.RescueData.MarkedExitCandidates1.plan, Koala6971.Band2327.RescueData.MarkedExitCandidates1.price, Koala6971.Band2327.RescueData.MarkedExitCandidates1.sources, Koala6971.Band2327.RescueData.MarkedExitCandidates1.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.MarkedExitCandidates1.price.fee, .standard⟩
theorem fee_exact : data.fee = 209613035474333819 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedMarkedExitCandidates1

namespace Koala6971.Band2327.Early.NearSavedMarkedExitCandidates2
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨344,4063,52,705,true⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.MarkedExitCandidates2.plan Koala6971.Band2327.RescueData.MarkedExitCandidates2.plan Koala6971.Band2327.RescueData.MarkedExitCandidates2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro _; exact ⟨by decide, by decide⟩
def data : NearCase 7 41 56 900465 :=
  ⟨Koala6971.Band2327.MainCases.MarkedExitCandidates2.plan, Koala6971.Band2327.MainCases.MarkedExitCandidates2.price, Koala6971.Band2327.MainCases.MarkedExitCandidates2.valid, Koala6971.Band2327.MainCases.MarkedExitCandidates2.priced, Koala6971.Band2327.MainCases.MarkedExitCandidates2.sources,
   Koala6971.Band2327.RescueData.MarkedExitCandidates2.plan, Koala6971.Band2327.RescueData.MarkedExitCandidates2.price, Koala6971.Band2327.RescueData.MarkedExitCandidates2.sources, Koala6971.Band2327.RescueData.MarkedExitCandidates2.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.MarkedExitCandidates2.price.fee, .standard⟩
theorem fee_exact : data.fee = 198860853843540849 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedMarkedExitCandidates2

namespace Koala6971.Band2327.Early.NearSavedQuarticIntervals1
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4383,79,1055,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuarticIntervals1.plan Koala6971.Band2327.RescueData.QuarticIntervals1.plan Koala6971.Band2327.RescueData.QuarticIntervals1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 30 33 514551 :=
  ⟨Koala6971.Band2327.MainCases.QuarticIntervals1.plan, Koala6971.Band2327.MainCases.QuarticIntervals1.price, Koala6971.Band2327.MainCases.QuarticIntervals1.valid, Koala6971.Band2327.MainCases.QuarticIntervals1.priced, Koala6971.Band2327.MainCases.QuarticIntervals1.sources,
   Koala6971.Band2327.RescueData.QuarticIntervals1.plan, Koala6971.Band2327.RescueData.QuarticIntervals1.price, Koala6971.Band2327.RescueData.QuarticIntervals1.sources, Koala6971.Band2327.RescueData.QuarticIntervals1.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuarticIntervals1.price.fee, .standard⟩
theorem fee_exact : data.fee = 213714248079505343 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuarticIntervals1

namespace Koala6971.Band2327.Early.NearSavedQuarticIntervals2
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4293,78,939,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuarticIntervals2.plan Koala6971.Band2327.RescueData.QuarticIntervals2.plan Koala6971.Band2327.RescueData.QuarticIntervals2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 34 37 514551 :=
  ⟨Koala6971.Band2327.MainCases.QuarticIntervals2.plan, Koala6971.Band2327.MainCases.QuarticIntervals2.price, Koala6971.Band2327.MainCases.QuarticIntervals2.valid, Koala6971.Band2327.MainCases.QuarticIntervals2.priced, Koala6971.Band2327.MainCases.QuarticIntervals2.sources,
   Koala6971.Band2327.RescueData.QuarticIntervals2.plan, Koala6971.Band2327.RescueData.QuarticIntervals2.price, Koala6971.Band2327.RescueData.QuarticIntervals2.sources, Koala6971.Band2327.RescueData.QuarticIntervals2.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuarticIntervals2.price.fee, .standard⟩
theorem fee_exact : data.fee = 213278830873712970 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuarticIntervals2

namespace Koala6971.Band2327.Early.NearSavedQuarticIntervals3
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4208,76,843,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuarticIntervals3.plan Koala6971.Band2327.RescueData.QuarticIntervals3.plan Koala6971.Band2327.RescueData.QuarticIntervals3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 38 40 514551 :=
  ⟨Koala6971.Band2327.MainCases.QuarticIntervals3.plan, Koala6971.Band2327.MainCases.QuarticIntervals3.price, Koala6971.Band2327.MainCases.QuarticIntervals3.valid, Koala6971.Band2327.MainCases.QuarticIntervals3.priced, Koala6971.Band2327.MainCases.QuarticIntervals3.sources,
   Koala6971.Band2327.RescueData.QuarticIntervals3.plan, Koala6971.Band2327.RescueData.QuarticIntervals3.price, Koala6971.Band2327.RescueData.QuarticIntervals3.sources, Koala6971.Band2327.RescueData.QuarticIntervals3.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuarticIntervals3.price.fee, .standard⟩
theorem fee_exact : data.fee = 212320778119368384 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuarticIntervals3

namespace Koala6971.Band2327.Early.NearSavedQuarticIntervals4
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4150,69,828,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuarticIntervals4.plan Koala6971.Band2327.RescueData.QuarticIntervals4.plan Koala6971.Band2327.RescueData.QuarticIntervals4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 41 44 514551 :=
  ⟨Koala6971.Band2327.MainCases.QuarticIntervals4.plan, Koala6971.Band2327.MainCases.QuarticIntervals4.price, Koala6971.Band2327.MainCases.QuarticIntervals4.valid, Koala6971.Band2327.MainCases.QuarticIntervals4.priced, Koala6971.Band2327.MainCases.QuarticIntervals4.sources,
   Koala6971.Band2327.RescueData.QuarticIntervals4.plan, Koala6971.Band2327.RescueData.QuarticIntervals4.price, Koala6971.Band2327.RescueData.QuarticIntervals4.sources, Koala6971.Band2327.RescueData.QuarticIntervals4.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuarticIntervals4.price.fee, .standard⟩
theorem fee_exact : data.fee = 213652989843063280 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuarticIntervals4

namespace Koala6971.Band2327.Early.NearSavedQuarticIntervals5
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4079,65,793,false⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuarticIntervals5.plan Koala6971.Band2327.RescueData.QuarticIntervals5.plan Koala6971.Band2327.RescueData.QuarticIntervals5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes; cases yes
def data : NearCase 4 45 48 514551 :=
  ⟨Koala6971.Band2327.MainCases.QuarticIntervals5.plan, Koala6971.Band2327.MainCases.QuarticIntervals5.price, Koala6971.Band2327.MainCases.QuarticIntervals5.valid, Koala6971.Band2327.MainCases.QuarticIntervals5.priced, Koala6971.Band2327.MainCases.QuarticIntervals5.sources,
   Koala6971.Band2327.RescueData.QuarticIntervals5.plan, Koala6971.Band2327.RescueData.QuarticIntervals5.price, Koala6971.Band2327.RescueData.QuarticIntervals5.sources, Koala6971.Band2327.RescueData.QuarticIntervals5.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuarticIntervals5.price.fee, .standard⟩
theorem fee_exact : data.fee = 215048703998728137 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuarticIntervals5

namespace Koala6971.Band2327.Early.NearSavedQuarticIntervals6
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4016,62,757,true⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuarticIntervals6.plan Koala6971.Band2327.RescueData.QuarticIntervals6.plan Koala6971.Band2327.RescueData.QuarticIntervals6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro _; exact ⟨by decide, by decide⟩
def data : NearCase 4 49 52 514551 :=
  ⟨Koala6971.Band2327.MainCases.QuarticIntervals6.plan, Koala6971.Band2327.MainCases.QuarticIntervals6.price, Koala6971.Band2327.MainCases.QuarticIntervals6.valid, Koala6971.Band2327.MainCases.QuarticIntervals6.priced, Koala6971.Band2327.MainCases.QuarticIntervals6.sources,
   Koala6971.Band2327.RescueData.QuarticIntervals6.plan, Koala6971.Band2327.RescueData.QuarticIntervals6.price, Koala6971.Band2327.RescueData.QuarticIntervals6.sources, Koala6971.Band2327.RescueData.QuarticIntervals6.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuarticIntervals6.price.fee, .standard⟩
theorem fee_exact : data.fee = 211845178822566439 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuarticIntervals6

namespace Koala6971.Band2327.Early.NearSavedQuarticIntervals7
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,3960,58,748,true⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.QuarticIntervals7.plan Koala6971.Band2327.RescueData.QuarticIntervals7.plan Koala6971.Band2327.RescueData.QuarticIntervals7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro _; exact ⟨by decide, by decide⟩
def data : NearCase 4 53 56 514551 :=
  ⟨Koala6971.Band2327.MainCases.QuarticIntervals7.plan, Koala6971.Band2327.MainCases.QuarticIntervals7.price, Koala6971.Band2327.MainCases.QuarticIntervals7.valid, Koala6971.Band2327.MainCases.QuarticIntervals7.priced, Koala6971.Band2327.MainCases.QuarticIntervals7.sources,
   Koala6971.Band2327.RescueData.QuarticIntervals7.plan, Koala6971.Band2327.RescueData.QuarticIntervals7.price, Koala6971.Band2327.RescueData.QuarticIntervals7.sources, Koala6971.Band2327.RescueData.QuarticIntervals7.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.QuarticIntervals7.price.fee, .standard⟩
theorem fee_exact : data.fee = 202321828310198467 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedQuarticIntervals7

namespace Koala6971.Band2327.Early.NearSavedRepricedHelperCases2
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit extra_eq)
open Koala6971.Band2327.Early (NearCase)
def terminalExit : Exit := ⟨335,4097,63,853,true⟩
theorem exit_checked : terminalExit.Valid Koala6971.Band2327.MainCases.RepricedHelperCases2.plan Koala6971.Band2327.RescueData.RepricedHelperCases2.plan Koala6971.Band2327.RescueData.RepricedHelperCases2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro _; exact ⟨by decide, by decide⟩
def data : NearCase 5 41 56 643189 :=
  ⟨Koala6971.Band2327.MainCases.RepricedHelperCases2.plan, Koala6971.Band2327.MainCases.RepricedHelperCases2.price, Koala6971.Band2327.MainCases.RepricedHelperCases2.valid, Koala6971.Band2327.MainCases.RepricedHelperCases2.priced, Koala6971.Band2327.MainCases.RepricedHelperCases2.sources,
   Koala6971.Band2327.RescueData.RepricedHelperCases2.plan, Koala6971.Band2327.RescueData.RepricedHelperCases2.price, Koala6971.Band2327.RescueData.RepricedHelperCases2.sources, Koala6971.Band2327.RescueData.RepricedHelperCases2.priced,
   rfl, rfl, rfl, by decide, terminalExit, exit_checked, Koala6971.Band2327.MainCases.RepricedHelperCases2.price.fee, .standard⟩
theorem fee_exact : data.fee = 224747588774784301 := by
  rw [NearCase.fee.eq_1 data, extra_eq data.exit Research6970.Height2313.Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel
theorem uniform_checked : data.uniform := by
  refine ⟨by decide, by decide, ?_⟩
  rw [fee_exact]; decide +kernel
end Koala6971.Band2327.Early.NearSavedRepricedHelperCases2
