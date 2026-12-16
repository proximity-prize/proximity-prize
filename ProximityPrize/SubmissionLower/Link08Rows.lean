import ProximityPrize.SubmissionLower.MidGlue

/-!
Nine seed intervals for the first exceptional divisor at heights 2620 through 3039.
The two avoiding banks charge the loss
at the lower seed endpoint. The first bank has reserve zero. The order of
the second bank is one more than its stated reserve.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Link08
noncomputable section
open P1_7 (Bank debit)
open P3_7_1 (BankOK checked)
open K1_14 (triangle)
open Part29 (fullVolume withSeeds withSeeds_ok)
open Lower6960.HelperSource (WidthGuard cutoffCount)
open Join04 (Avoid)

def r600:Bank:= ⟨⟨600,835,182,0⟩,6561258536960,13523494720⟩
def r800:Bank:= ⟨⟨800,1113,243,0⟩,15538148868096,42638292041⟩
def r1000:Bank:= ⟨⟨1000,1391,304,0⟩,30330999275520,103947228761⟩
def r1400:Bank:= ⟨⟨1400,1947,426,0⟩,83175119519744,398665002784⟩
def r1800:Bank:= ⟨⟨1800,2504,547,0⟩,176469644410880,1088249494952⟩

private theorem ok600:BankOK r600:=
  checked r600 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))
private theorem ok800:BankOK r800:=
  checked r800 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))
private theorem ok1000:BankOK r1000:=
  checked r1000 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))
private theorem ok1400:BankOK r1400:=
  checked r1400 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))
private theorem ok1800:BankOK r1800:=
  checked r1800 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

def r990:Bank:= ⟨⟨990,1376,306,0⟩,29804138594304,100895626174⟩
private theorem ok990:BankOK r990:=
  checked r990 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

def r1920:Bank:= ⟨⟨1920,2666,595,0⟩,217337359237120,1421597134697⟩
private theorem ok1920:BankOK r1920:=
  checked r1920 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

set_option maxHeartbeats 18000000 in
theorem q0:Avoid 2 41 (withSeeds r1800 10850) 0:=by
  refine ⟨withSeeds_ok ok1800 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 547 < 131071-h; omega, by change 2504 * (131071-h) < 1800 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r1800 10850) 0 2 1 41 8137 [2631,2669,2789,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t0:Avoid 2 41 (withSeeds r1400 13100) 13:=by
  refine ⟨withSeeds_ok ok1400 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 426 < 131071-h; omega, by change 1947 * (131071-h) < 1400 * 179516 - 2*h*13; omega,
    Part29.certified (withSeeds r1400 13100) 13 2 1 41 10480 [2623,2636,2677,2808,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem q1:Avoid 2 56 (withSeeds r1400 7250) 0:=by
  refine ⟨withSeeds_ok ok1400 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 426 < 131071-h; omega, by change 1947 * (131071-h) < 1400 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r1400 7250) 0 2 1 56 5437 [2638,2699,2894,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t1:Avoid 2 56 (withSeeds r600 5750) 8:=by
  refine ⟨withSeeds_ok ok600 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 182 < 131071-h; omega, by change 835 * (131071-h) < 600 * 179516 - 2*h*8; omega,
    Part29.certified (withSeeds r600 5750) 8 2 1 56 4600 [2626,2651,2737,3033,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem q2:Avoid 3 31 (withSeeds r1000 11750) 0:=by
  refine ⟨withSeeds_ok ok1000 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 304 < 131071-h; omega, by change 1391 * (131071-h) < 1000 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r1000 11750) 0 3 1 31 9693 [2623,2636,2678,2815,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t2:Avoid 3 31 (withSeeds r1800 23300) 8:=by
  refine ⟨withSeeds_ok ok1800 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 547 < 131071-h; omega, by change 2504 * (131071-h) < 1800 * 179516 - 2*h*8; omega,
    Part29.certified (withSeeds r1800 23300) 8 3 1 31 19222 [2622,2631,2659,2747,3024,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem q3:Avoid 3 34 (withSeeds r990 9800) 0:=by
  refine ⟨withSeeds_ok ok990 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 306 < 131071-h; omega, by change 1376 * (131071-h) < 990 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r990 9800) 0 3 1 34 8085 [2690,2926,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t3:Avoid 3 34 (withSeeds r1920 19600) 15:=by
  refine ⟨withSeeds_ok ok1920 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 595 < 131071-h; omega, by change 2666 * (131071-h) < 1920 * 179516 - 2*h*15; omega,
    Part29.certified (withSeeds r1920 19600) 15 3 1 34 15680 [2623,2635,2673,2791,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem q4:Avoid 3 47 (withSeeds r800 4950) 0:=by
  refine ⟨withSeeds_ok ok800 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 243 < 131071-h; omega, by change 1113 * (131071-h) < 800 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r800 4950) 0 3 1 47 3712 [2645,2732,3023,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t4:Avoid 3 47 (withSeeds r800 9600) 11:=by
  refine ⟨withSeeds_ok ok800 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 243 < 131071-h; omega, by change 1113 * (131071-h) < 800 * 179516 - 2*h*11; omega,
    Part29.certified (withSeeds r800 9600) 11 3 1 47 7920 [2623,2637,2683,2836,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem q5:Avoid 4 24 (withSeeds r600 19900) 0:=by
  refine ⟨withSeeds_ok ok600 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 182 < 131071-h; omega, by change 835 * (131071-h) < 600 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r600 19900) 0 4 1 24 14925 [2624,2641,2700,2903,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t5:Avoid 4 24 (withSeeds r1400 37100) 11:=by
  refine ⟨withSeeds_ok ok1400 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 426 < 131071-h; omega, by change 1947 * (131071-h) < 1400 * 179516 - 2*h*11; omega,
    Part29.certified (withSeeds r1400 37100) 11 4 1 24 27825 [2623,2636,2677,2807,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem q6:Avoid 4 41 (withSeeds r600 6100) 0:=by
  refine ⟨withSeeds_ok ok600 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 182 < 131071-h; omega, by change 835 * (131071-h) < 600 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r600 6100) 0 4 1 41 5032 [2791,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t6:Avoid 4 41 (withSeeds r800 14900) 10:=by
  refine ⟨withSeeds_ok ok800 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 243 < 131071-h; omega, by change 1113 * (131071-h) < 800 * 179516 - 2*h*10; omega,
    Part29.certified (withSeeds r800 14900) 10 4 1 41 13037 [2629,2662,2772,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem q7:Avoid 5 20 (withSeeds r600 9300) 0:=by
  refine ⟨withSeeds_ok ok600 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 182 < 131071-h; omega, by change 835 * (131071-h) < 600 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r600 9300) 0 5 1 20 6975 [2629,2663,2781,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t7:Avoid 5 20 (withSeeds r800 22100) 9:=by
  refine ⟨withSeeds_ok ok800 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 243 < 131071-h; omega, by change 1113 * (131071-h) < 800 * 179516 - 2*h*9; omega,
    Part29.certified (withSeeds r800 22100) 9 5 1 20 15624 [2624,2640,2694,2873,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem q8:Avoid 6 17 (withSeeds r600 7200) 0:=by
  refine ⟨withSeeds_ok ok600 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 182 < 131071-h; omega, by change 835 * (131071-h) < 600 * 179516 - 2*h*0; omega,
    Part29.certified (withSeeds r600 7200) 0 6 1 17 5090 [2636,2695,2899,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

set_option maxHeartbeats 18000000 in
theorem t8:Avoid 6 17 (withSeeds r600 18000) 10:=by
  refine ⟨withSeeds_ok ok600 _,by decide,?_⟩
  intro h lo hi
  exact ⟨by change 182 < 131071-h; omega, by change 835 * (131071-h) < 600 * 179516 - 2*h*10; omega,
    Part29.certified (withSeeds r600 18000) 10 6 1 17 12726 [2627,2654,2747,3039] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

end
end Koala6980.Link08
