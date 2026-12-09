import ProximityPrize.SubmissionLower.Band2351_RescueDataA
import ProximityPrize.SubmissionLower.Band2351_HeavyData1
import ProximityPrize.SubmissionLower.Band2351_HeavyData2

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

def heavyIvls (am wm dm : ℕ) (hh1p idp : Bool) : List ChoiceRec :=
  let key := (((am * 3 + wm) * 3 + dm) * 2 + (if hh1p then 1 else 0)) * 2 + (if idp then 1 else 0)
  if Nat.ble am 15 then heavyIvls1 key else heavyIvls2 key

def heavyKeyOk (am wm dm : ℕ) (hh1p idp : Bool) : Bool :=
  let sm := 31 - am
  let ivls := heavyIvls am wm dm hh1p idp
  ivls.all (fun iv =>
    let hasLW := ivls.any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)
    choiceRecOk am wm dm hh1p hasLW iv) &&
  ([2, 3, 4, 5, 6, 7] : List ℕ).all (fun a =>
    let hmin := heavyMinOf a
    let smax := smaxMask sm a
    if Nat.ble hmin smax then
      (List.range (smax + 1 - hmin)).all (fun d =>
        let s := hmin + d
        if isDeepOf a s == idp then
          ivls.any (fun iv => !iv.isLW && iv.a == a && Nat.ble iv.slo s && Nat.ble s iv.shi)
        else true)
    else true)

end Koala6976.Band2351.RescueTables
