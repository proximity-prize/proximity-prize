import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win5)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4)
open Koala7014.ReverseCheck

private def data_w5 : FastRevData :=
  { B := 276566838422997467, u0d := 136, u0t := 43, u0u := 20, u0w := 43, u0a := 85058, u1d := 75, u1t := 23, u1u := 11, u1w := 24, u9d := 26, u9t := 8, u9u := 3, u9w := 8, u9a := 398, q1d := 151, q1t := 47, q1u := 22, q1w := 48, A1 := 14332, b00 := 65607006740160, b01 := 0, b02 := 48991319163576, b03 := 293805291053760, b04 := 0, c10 := 588103120306431, c11 := 73650539607055, c12 := 525098600629781, c13 := 2539190094839563, c14 := 764188073, m00 := 0, m01 := 183240753323, m02 := 2032040594090, m03 := 11140792308405, m04 := 1945369, m10 := 183240753323, m11 := -54776741398509, m12 := 0, m13 := 54593500645187, m14 := 43, m20 := 2032040594090, m21 := 0, m22 := -133500626501271, m23 := 65734292953592, m24 := 1967080, m30 := 11140792308405, m31 := 54593500645187, m32 := 65734292953592, m33 := -65734292953591, m34 := 8899159, m40 := 1945369, m41 := 43, m42 := 1967080, m43 := 8899159, m44 := 0, e0 := 85397519000693, e1 := 0, e2 := 34105804593979, e3 := 210986379680106, e4 := 73457614, EB := 12426634273830781, p0 := ⟨0, 75, 26881773094596, 56, 35072978156444, 44, 39681852197001, 38, 67278331813870, 33, 45260499390693, 30, 54508618041801, 28, 0, 26⟩, p1 := ⟨0, 23, 0, 17, 0, 14, 0, 12, 0, 10, 0, 9, 7611598217124, 8, 0, 8⟩, p2 := ⟨144004490886601, 11, 134603823637159, 7, 0, 6, 0, 5, 143501479774265, 4, 109477276504101, 4, 220183406872084, 3, 0, 3⟩, p3 := ⟨0, 24, 46459222236909, 17, 224346537007920, 14, 195258192043510, 12, 166036885710667, 10, 245717107224515, 9, 105105123630671, 8, 0, 8⟩ }

private theorem hdata_w5 : mkFastRevData win5 = data_w5 := by decide +kernel

theorem guards_w5_ok : reverseGuardsBool win5 = true := by decide +kernel

private theorem rev_w5_boxes :
    checkBoxFuel data_w5 274529796612377112 20 0 data_w5.u1d 0 data_w5.u1t 0 data_w5.u1u 0 data_w5.u1w = true := by
  decide +kernel

theorem rev_w5_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes win5.ones ⟨1, by decide⟩).1) :
    reverseExpr win5 Xstar ≤ 274529796612377112 :=
  reverse_check_boxes_of_data hdata_w5 rev_w5_boxes hch hle

end Koala7014.MiddleWindowCerts
