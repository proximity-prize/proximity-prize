import ProximityPrize.SubmissionLower.Layer90Ledger
import ProximityPrize.SubmissionLower.Band78A1_WideData
import ProximityPrize.SubmissionLower.WideHelper6990
import ProximityPrize.SubmissionLower.Layer90AxisRound

/- Seven directional tiers, adapted from gunjoh001 8991a39f (Apache-2.0).
   The first axis contains the chosen helper. The other axis is used only by
   the reserve tests. The base factor 1 divides every polynomial even on this
   larger box, and the ledger charges only the first axis. -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option autoImplicit false
noncomputable section
namespace Layer89.Ninety
open Dir
namespace AX6990

abbrev u : Bank := ⟨Koala6978.Band78A1.WideHelper6990.bank 4,154348⟩
abbrev es : List Point := [⟨0,0,0⟩]

def ps66 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,37⟩,37,12348,142000,[2394,2413,2484,2619]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,0⟩,0,81298,106114,[2390,2394,2409,2465,2619]⟩]
theorem ok66 : Entries u 81298 66 62 ps66 := by decide +kernel
theorem guard66 : ∀ e ∈ es, Guard u 81298 121654 2 ps66 e := by decide +kernel
theorem go66 : u.Fit 66 := by decide +kernel

def ps86 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,43⟩,43,14275,130000,[2392,2403,2445,2602,2619]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,34⟩,34,19073,134000,[2390,2394,2409,2465,2619]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,81298,106114,[2619]⟩]
theorem ok86 : Entries u 81298 86 62 ps86 := by decide +kernel
theorem guard86 : ∀ e ∈ es, Guard u 81298 199589 3 ps86 e := by decide +kernel
theorem go86 : u.Fit 86 := by decide +kernel

def ps106 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,50⟩,50,14348,140000,[2390,2394,2409,2465,2619]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,42⟩,42,18689,134000,[2390,2393,2405,2450,2618,2619]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,81298,106114,[2619]⟩]
theorem ok106 : Entries u 81298 106 62 ps106 := by decide +kernel
theorem guard106 : ∀ e ∈ es, Guard u 81298 208557 3 ps106 e := by decide +kernel
theorem go106 : u.Fit 106 := by decide +kernel

def ps129 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,61⟩,61,16348,138000,[2392,2403,2444,2598,2619]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,53⟩,53,18867,134000,[2390,2394,2409,2465,2619]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,81298,106114,[2573,2619]⟩]
theorem ok129 : Entries u 81298 129 62 ps129 := by decide +kernel
theorem guard129 : ∀ e ∈ es, Guard u 81298 220888 3 ps129 e := by decide +kernel
theorem go129 : u.Fit 129 := by decide +kernel

def ps155 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,79⟩,79,16348,138000,[2391,2398,2424,2522,2619]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,70⟩,70,20229,130000,[2390,2393,2405,2449,2614,2619]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,81298,106114,[2395,2417,2500,2619]⟩]
theorem ok155 : Entries u 81298 155 62 ps155 := by decide +kernel
theorem guard155 : ∀ e ∈ es, Guard u 81298 239945 3 ps155 e := by decide +kernel
theorem go155 : u.Fit 155 := by decide +kernel

def ps179 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,101⟩,101,20348,134000,[2392,2403,2444,2598,2619]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,93⟩,93,20348,134000,[2393,2408,2465,2619]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,78⟩,78,29171,125000,[2390,2393,2405,2450,2618,2619]⟩,
  ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,81298,106114,[2535,2619]⟩]
theorem ok179 : Entries u 81298 179 62 ps179 := by decide +kernel
theorem guard179 : ∀ e ∈ es, Guard u 81298 330211 5 ps179 e := by decide +kernel
theorem go179 : u.Fit 179 := by decide +kernel

def ps200 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,130⟩,130,23399,130000,[2390,2394,2409,2465,2619]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,121⟩,121,24348,130000,[2393,2408,2464,2619]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,109⟩,109,24348,130000,[2392,2403,2444,2598,2619]⟩,
  ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,81298,106114,[2393,2408,2465,2619]⟩]
theorem ok200 : Entries u 81298 200 62 ps200 := by decide +kernel
theorem guard200 : ∀ e ∈ es, Guard u 81298 364962 5 ps200 e := by decide +kernel
theorem go200 : u.Fit 200 := by decide +kernel

open Koala6978.Band78A1.WideData
theorem result : AxLedger u 81298 62 es 226 {bankwideFree25.shape with U:=14924} 4559 := by
  refine ⟨⟨10000000000,161290323,[⟨66,151515152,121654⟩,⟨86,116279070,199589⟩,
    ⟨106,94339623,208557⟩,⟨129,77519380,220888⟩,⟨155,64516130,239945⟩,
    ⟨179,55865922,330211⟩,⟨200,50000000,364962⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps66, _, ok66, guard66, go66, by decide⟩
  · exact ⟨by decide +kernel, ps86, _, ok86, guard86, go86, by decide⟩
  · exact ⟨by decide +kernel, ps106, _, ok106, guard106, go106, by decide⟩
  · exact ⟨by decide +kernel, ps129, _, ok129, guard129, go129, by decide⟩
  · exact ⟨by decide +kernel, ps155, _, ok155, guard155, go155, by decide⟩
  · exact ⟨by decide +kernel, ps179, _, ok179, guard179, go179, by decide⟩
  · exact ⟨by decide +kernel, ps200, _, ok200, guard200, go200, by decide⟩
end AX6990
end Layer89.Ninety
end
