import ProximityPrize.SubmissionLower.Grid01
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem edge_27_10_slope27 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 27 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8576482026668⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope28 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 28 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8578224674054⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope29 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 29 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8579969982759⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope30 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 30 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8581726346354⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope31 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 31 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8583485303029⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope32 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 32 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8585308201962⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope33 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 33 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8587243868062⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope34 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 34 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8589191540662⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope35 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 35 j :=
  slopeList_sound (ts:=[
    ⟨3580,1640,3427,37,593,3692780,8591142630286⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope36 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 36 j :=
  slopeList_sound (ts:=[
    ⟨3225,1484,3074,33,727,3580355,5673007784936⟩,
    ⟨3580,1640,3427,37,593,3692780,8593105793158⟩]) (by decide +kernel) hl hh

theorem edge_27_10_slope37 (j : ℕ) (hl : 3565350 ≤ j) (hh : j ≤ 3692780) :
    Contact.SlopeSupply 132050 27 10 (Raw.millionBillion 135) 37 j :=
  slopeList_sound (ts:=[
    ⟨3225,1484,3074,33,727,3617955,5675281194767⟩,
    ⟨3580,1640,3427,37,593,3692780,8595072307972⟩]) (by decide +kernel) hl hh

theorem edge_27_10 : Contact.GridCertificate 132050 27 10 (Raw.millionBillion 135) := by
  refine split_grid (l:=3692780) (ts:=[
    ⟨3594,1711,3448,37,3786203,9533550393570⟩,
    ⟨3054,1505,2962,32,3913827,5425719980588⟩,
    ⟨2317,1178,2261,24,4096196,1955553240760⟩,
    ⟨884,476,870,9,4358876,47258376556⟩,
    ⟨941,451,930,9,4688847,49794793117⟩,
    ⟨685,452,715,7,5520242,29901669927⟩,
    ⟨2133,1495,2255,20,6372415,3619102475989⟩,
    ⟨1167,840,1161,8,6599801,361556539715⟩]) (by decide +kernel) ?_ (by decide +kernel)
  intro r j hl hh hi hj
  interval_cases r
  · exact edge_27_10_slope27 j hi hj
  · exact edge_27_10_slope28 j hi hj
  · exact edge_27_10_slope29 j hi hj
  · exact edge_27_10_slope30 j hi hj
  · exact edge_27_10_slope31 j hi hj
  · exact edge_27_10_slope32 j hi hj
  · exact edge_27_10_slope33 j hi hj
  · exact edge_27_10_slope34 j hi hj
  · exact edge_27_10_slope35 j hi hj
  · exact edge_27_10_slope36 j hi hj
  · exact edge_27_10_slope37 j hi hj

theorem edge_29_10 : Contact.GridCertificate 132050 29 10 (Raw.millionBillion 135) :=
  grid_sound (xs:=[
    ⟨4715,2361,4614,49,4099826,32875207688191⟩,
    ⟨884,476,870,9,4315220,47301044908⟩,
    ⟨942,452,929,9,4639959,49923484819⟩,
    ⟨2785,1727,2845,28,5148633,7124939016109⟩,
    ⟨947,451,942,8,5628456,55132646268⟩,
    ⟨686,452,717,6,6766709,33330813857⟩,
    ⟨1500,750,1275,4,6956547,472007737878⟩]) (by decide +kernel)

theorem edge_23_11_slope23 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 23 j :=
  slopeList_sound (ts:=[
    ⟨5213,2247,4779,52,827,3055951,32688675643391⟩,
    ⟨5198,2246,4793,52,795,3171412,32899525237293⟩,
    ⟨5220,2306,4834,52,807,3252674,35417593766308⟩,
    ⟨4598,2042,4284,46,743,3357485,21806071202004⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope24 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 24 j :=
  slopeList_sound (ts:=[
    ⟨5213,2247,4779,52,827,3056866,32693990577941⟩,
    ⟨5198,2246,4793,52,795,3174284,32904686817942⟩,
    ⟨5220,2306,4834,52,807,3255894,35423207403708⟩,
    ⟨4598,2042,4284,46,743,3357485,21810060553660⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope25 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 25 j :=
  slopeList_sound (ts:=[
    ⟨5213,2247,4779,52,827,3078276,32699307860151⟩,
    ⟨4381,1907,4043,44,687,3177344,16836506806920⟩,
    ⟨5220,2306,4834,52,807,3259361,35428826148308⟩,
    ⟨4598,2042,4284,46,743,3357485,21814053821940⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope26 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 26 j :=
  slopeList_sound (ts:=[
    ⟨5213,2247,4779,52,827,3058819,32704650385446⟩,
    ⟨5198,2246,4793,52,795,3180769,32915043772029⟩,
    ⟨5220,2306,4834,52,807,3263314,35434471346108⟩,
    ⟨4598,2042,4284,46,743,3357485,21818067561876⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope27 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 27 j :=
  slopeList_sound (ts:=[
    ⟨5213,2247,4779,52,827,3059912,32709995101371⟩,
    ⟨5198,2246,4793,52,795,3184474,32920239012689⟩,
    ⟨5220,2306,4834,52,807,3267660,35440121676708⟩,
    ⟨4598,2042,4284,46,743,3357485,21822085103988⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope28 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 28 j :=
  slopeList_sound (ts:=[
    ⟨5213,2247,4779,52,827,3104022,32715391487574⟩,
    ⟨4381,1907,4043,44,687,3190424,16845109011305⟩,
    ⟨5220,2306,4834,52,807,3273454,35446030196518⟩,
    ⟨4598,2042,4284,46,743,3357485,21826178826142⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope29 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 29 j :=
  slopeList_sound (ts:=[
    ⟨5213,2247,4779,52,827,3064125,32721391964548⟩,
    ⟨5198,2246,4793,52,795,3190169,32930683697489⟩,
    ⟨4697,2033,4338,47,754,3214932,22098792337898⟩,
    ⟨4572,1989,4227,45,704,3285050,20251907326745⟩,
    ⟨4598,2042,4284,46,743,3357485,21830625153142⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope30 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 30 j :=
  slopeList_sound (ts:=[
    ⟨4620,1991,4249,46,792,3162831,20339769855974⟩,
    ⟨5380,2347,4954,53,919,3216604,38672437724480⟩,
    ⟨5351,2346,4956,53,879,3294557,38679328639474⟩,
    ⟨4559,1991,4236,45,726,3357485,20399270776127⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope31 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 31 j :=
  slopeList_sound (ts:=[
    ⟨5480,2382,5067,55,959,3224626,41391013202933⟩,
    ⟨5064,2216,4689,50,901,3300335,30923195141424⟩,
    ⟨4559,1991,4236,45,726,3357485,20402834004219⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope32 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 32 j :=
  slopeList_sound (ts:=[
    ⟨5480,2382,5067,55,959,3166910,41400797662465⟩,
    ⟨5190,2262,4794,51,1033,3275760,33713910754441⟩,
    ⟨5232,2311,4868,52,1018,3357485,36217184172189⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope33 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 33 j :=
  slopeList_sound (ts:=[
    ⟨4475,1959,4130,44,960,3259406,18737357325139⟩,
    ⟨3960,1738,3678,39,786,3357485,11716590537078⟩]) (by decide +kernel) hl hh

theorem edge_23_11_slope34 (j : ℕ) (hl : 3037150 ≤ j) (hh : j ≤ 3357485) :
    Contact.SlopeSupply 132050 23 11 (Raw.millionBillion 135) 34 j :=
  slopeList_sound (ts:=[
    ⟨4475,1959,4130,44,960,3177327,18743907629019⟩,
    ⟨3960,1738,3678,39,786,3357485,11720242776438⟩]) (by decide +kernel) hl hh

theorem edge_23_11 : Contact.GridCertificate 132050 23 11 (Raw.millionBillion 135) := by
  refine split_grid (l:=3357485) (ts:=[
    ⟨5371,2348,4970,52,3366865,39439696851786⟩,
    ⟨5364,2348,4970,52,3392227,39438788009020⟩,
    ⟨5353,2349,4967,52,3413593,39412722910760⟩,
    ⟨5310,2357,4943,52,3443899,39208521206627⟩,
    ⟨5284,2359,4936,52,3489225,39135168751591⟩,
    ⟨5365,2403,5032,53,3545818,42208187175841⟩,
    ⟨5208,2382,4891,51,3610224,39405249830860⟩,
    ⟨5168,2384,4885,51,3698092,39345788160292⟩,
    ⟨5129,2402,4858,50,3789227,39827436202302⟩,
    ⟨5014,2427,4805,50,3909630,39569362682551⟩,
    ⟨4922,2465,4751,49,4054731,40158401495268⟩,
    ⟨4030,2098,3921,40,4228009,19949940773851⟩,
    ⟨3683,2065,3630,37,4424615,16630858909963⟩,
    ⟨3261,1946,3264,33,4695810,12020731588000⟩,
    ⟨3035,1891,3074,30,5072414,10308992938021⟩,
    ⟨2754,1837,2854,27,5598418,8565160334717⟩,
    ⟨1422,1005,1493,13,6064682,735037321072⟩]) (by decide +kernel) ?_ (by decide +kernel)
  intro r j hl hh hi hj
  interval_cases r
  · exact edge_23_11_slope23 j hi hj
  · exact edge_23_11_slope24 j hi hj
  · exact edge_23_11_slope25 j hi hj
  · exact edge_23_11_slope26 j hi hj
  · exact edge_23_11_slope27 j hi hj
  · exact edge_23_11_slope28 j hi hj
  · exact edge_23_11_slope29 j hi hj
  · exact edge_23_11_slope30 j hi hj
  · exact edge_23_11_slope31 j hi hj
  · exact edge_23_11_slope32 j hi hj
  · exact edge_23_11_slope33 j hi hj
  · exact edge_23_11_slope34 j hi hj

end Aster71.Biv
end
