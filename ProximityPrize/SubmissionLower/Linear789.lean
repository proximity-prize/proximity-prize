import ProximityPrize.SubmissionLower.LowRows107
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "D000123" x:max => pd 0 (D00123 x)
local notation "D000222" x:max => pd 0 (D00222 x)
local notation "D001113" x:max => pd 0 (D01113 x)
local notation "D001122" x:max => pd 0 (D01122 x)
local notation "D011112" x:max => pd 0 (D11112 x)
local notation "D111111" x:max => pd 1 (D11111 x)
local notation "D0000123" x:max => pd 0 (D000123 x)
local notation "D0000222" x:max => pd 0 (D000222 x)
local notation "D0001113" x:max => pd 0 (D001113 x)
local notation "D0001122" x:max => pd 0 (D001122 x)
local notation "D0011112" x:max => pd 0 (D011112 x)
local notation "D0111111" x:max => pd 0 (D111111 x)
local notation "D00000123" x:max => pd 0 (D0000123 x)
local notation "D00000222" x:max => pd 0 (D0000222 x)
local notation "D00001113" x:max => pd 0 (D0001113 x)
local notation "D00001122" x:max => pd 0 (D0001122 x)
local notation "D00011112" x:max => pd 0 (D0011112 x)
local notation "D00111111" x:max => pd 0 (D0111111 x)
local notation "D000000123" x:max => pd 0 (D00000123 x)
local notation "D000000222" x:max => pd 0 (D00000222 x)
local notation "D000001113" x:max => pd 0 (D00001113 x)
local notation "D000001122" x:max => pd 0 (D00001122 x)
local notation "D000011112" x:max => pd 0 (D00011112 x)
local notation "D000111111" x:max => pd 0 (D00111111 x)
local notation "D0000000123" x:max => pd 0 (D000000123 x)
local notation "D0000000222" x:max => pd 0 (D000000222 x)
local notation "D0000001113" x:max => pd 0 (D000001113 x)
local notation "D0000001122" x:max => pd 0 (D000001122 x)
local notation "D0000011112" x:max => pd 0 (D000011112 x)
local notation "D0000111111" x:max => pd 0 (D000111111 x)
local notation "D00000000123" x:max => pd 0 (D0000000123 x)
local notation "D00000000222" x:max => pd 0 (D0000000222 x)
local notation "D00000001113" x:max => pd 0 (D0000001113 x)
local notation "D00000001122" x:max => pd 0 (D0000001122 x)
local notation "D00000011112" x:max => pd 0 (D0000011112 x)
local notation "D00000111111" x:max => pd 0 (D0000111111 x)
theorem ndA2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (D222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 3 8 ⟨0,0,3,0⟩
  [12656704,6488160] (by decide+kernel)
theorem ndA1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (D123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 3 36 ⟨0,1,1,1⟩
  [6294528,12592160,12657665,12722209,14877729] (by decide+kernel)
theorem ndA0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D1122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 24 ⟨0,2,2,0⟩
  [16785504,6422656,52502593,52568098,25428034] (by decide+kernel)
theorem ndz6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D0222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 16 ⟨1,0,3,0⟩
  [8396896,6422656] (by decide+kernel)
theorem ndz9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D1113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 6 ⟨0,3,0,1⟩
  [14754818,4197377,4457475] (by decide+kernel)
theorem ndz5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D0123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 36 ⟨1,1,1,1⟩
  [6299744,4197377,14689313,4260960] (by decide+kernel)
theorem ndz8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D11112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 10 ⟨0,4,1,0⟩
  [21110788,6291616,21037185,23330852,44171362,42139715] (by decide+kernel)
theorem nb32(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D01122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 120 ⟨1,2,2,0⟩
  [8388768,86056995,23134337,42139715] (by decide+kernel)
theorem nb30(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D00222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 80 ⟨2,0,3,0⟩
  [6291616,86056995,125837378,21037185,86114402,42139715] (by decide+kernel)
theorem nb31(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D01113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 180 ⟨1,3,0,1⟩
  [107094020,10485920,169878531,44113955,125837378,62980225,105055236,128057442,84082755,44041313,128058403,125831202] (by decide+kernel)
theorem nb3Z(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D00123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 432 ⟨2,1,1,1⟩
  [8527876,4194464,83895299,134291491,102768706,39911553,10683396,75628642,44236867,33555553,52560931,27265058] (by decide+kernel)
theorem ndz7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 1 ⟨0,6,0,0⟩
  [27402245,4521990] (by decide+kernel)
theorem ndz4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 10 ⟨1,4,1,0⟩
  [8527877,21045284,10747941] (by decide+kernel)
theorem ndz2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 120 ⟨2,2,2,0⟩
  [35790853,169943076,25165985,167780419,33816613,65077378] (by decide+kernel)
theorem ndy8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 80 ⟨3,0,3,0⟩
  [8527877,42016804,14680225,44048451,10747941,21037186] (by decide+kernel)
theorem ndz1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 60 ⟨2,3,0,1⟩
  [14819333,23077892,12780549] (by decide+kernel)
theorem ndy7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 720 ⟨3,1,1,1⟩
  [19013637,104866820,83959844,12583073,41951299,8586245,8650789,44105858,128058404,41944162] (by decide+kernel)
theorem ndz3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 7 ⟨1,6,0,0⟩
  [31531014,8650759] (by decide+kernel)
theorem ndz0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 210 ⟨2,4,1,0⟩
  [29433862,8650759,176168997,90374182] (by decide+kernel)
theorem nb3Y(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 840 ⟨3,2,2,0⟩
  [176234502,17039367,530587685,295895078,880934981,146800771,589365348] (by decide+kernel)
theorem nb3W(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 280 ⟨4,0,3,0⟩
  [90251270,19136519,176168997,205717542,530710597,148897923,440467556] (by decide+kernel)
theorem nb3X(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 840 ⟨3,3,0,1⟩
  [90251270,6553607,117572614,90179589] (by decide+kernel)
theorem nb3V(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 2520 ⟨4,1,1,1⟩
  [119611398,8650759,352329765,176292870,119734310,176162821,528613445,146800771,589365348,882967589,440403012] (by decide+kernel)
theorem ndy9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 7 ⟨2,6,0,0⟩
  [4268039] (by decide+kernel)
theorem ndy6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 210 ⟨3,4,1,0⟩
  [4268039,31465510] (by decide+kernel)
theorem ndy4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 420 ⟨4,2,2,0⟩
  [4268039,60825638,29491270] (by decide+kernel)
theorem ndy1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 56 ⟨5,0,3,0⟩
  [4268039,90185766,58851398,31522917] (by decide+kernel)
theorem ndy3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 210 ⟨4,3,0,1⟩
  [6365191,4326407] (by decide+kernel)
theorem ndy0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 504 ⟨5,1,1,1⟩
  [18948103,29368358,16909319,31523878] (by decide+kernel)
theorem ndy5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 28 ⟨3,6,0,0⟩
  [4202504] (by decide+kernel)
theorem ndy2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 140 ⟨4,4,1,0⟩
  [4202504,6422568] (by decide+kernel)
theorem nb3U(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 336 ⟨5,2,2,0⟩
  [12591112,19005480,16842823] (by decide+kernel)
theorem nb3S(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 112 ⟨6,0,3,0⟩
  [58728456,90308648,125894727,60817510] (by decide+kernel)
theorem nb3T(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 336 ⟨5,3,0,1⟩
  [6299656,4260872] (by decide+kernel)
theorem nb3R(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 672 ⟨6,1,1,1⟩
  [31465480,21038088,16908328,35652647] (by decide+kernel)
theorem force8_222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 8 ⟨0,0,3,0⟩
  [12722240,6553696] (by decide+kernel)
theorem nb4u(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,1,1,1⟩
  [6301696,8463392,8528897,8593441,10748961] (by decide+kernel)
theorem nb4t(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D1122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,2,2,0⟩
  [18882656,12714112,50405441,52568098,35848289,25428034] (by decide+kernel)
theorem nb4p(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D0222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 16 ⟨1,0,3,0⟩
  [8396896,6422656] (by decide+kernel)
theorem nb4s(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D1113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,3,0,1⟩
  [18882656,19079171,6422656,52503554,16780289,33621088,17040387,27265088] (by decide+kernel)
theorem nb4o(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D0123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 144 ⟨1,1,1,1⟩
  [52437088,4325504,50405441,16780289,52438049,50398304,19071073,27265088] (by decide+kernel)
theorem nb4r(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D11112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 2 ⟨0,4,1,0⟩
  [4399108,8396897,16916515,27336770,6422657,6619172,8585314] (by decide+kernel)
theorem nb4n(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D01122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 120 ⟨1,2,2,0⟩
  [12648608,41951329,128000066,65142913,84082786] (by decide+kernel)
theorem nb4j(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D00222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 16 ⟨2,0,3,0⟩
  [8396897,6422657] (by decide+kernel)
theorem nb4m(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D01113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 24 ⟨1,3,0,1⟩
  [14884868,35726339,12846084,8391682] (by decide+kernel)
theorem nb4i(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D00123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 1440 ⟨2,1,1,1⟩
  [39911584,211820641,251732034,62915712,104988801,83889154,253764642,86179938] (by decide+kernel)
theorem nb4q(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 1 ⟨0,6,0,0⟩
  [27402245,4521990,125838340,65079300] (by decide+kernel)
theorem nb4l(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 10 ⟨1,4,1,0⟩
  [21110789,85992452,6291617,23330853,21037186,42010628,42139716,44171363] (by decide+kernel)
theorem nbl1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 120 ⟨2,2,2,0⟩
  [27402245,167781380,44113956,16777377,25428005,65077378,86050820,44236868,84017251] (by decide+kernel)
theorem force8_000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 80 ⟨3,0,3,0⟩
  [25305093,128000036,14680225,125837379,27525157,62980226,126025796,170000483] (by decide+kernel)
theorem nbl0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 240 ⟨2,3,0,1⟩
  [81928197,230695940,107028516,23068833,125837379,117638149,40108069,125894786,211879940,209911876,253886563,128058404,44041314,125831203] (by decide+kernel)
theorem nbk9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 480 ⟨3,1,1,1⟩
  [6430725,148907012,188817444,12583073,127934531,19072005,21233701,86048898,125896708,128122948,167903331,44172324,41944162,44042275] (by decide+kernel)
theorem nb4k(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 7 ⟨1,6,0,0⟩
  [31596550,8716295] (by decide+kernel)
theorem nb4h(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 210 ⟨2,4,1,0⟩
  [29499398,8716295,176234533,90439718] (by decide+kernel)
theorem nb4f(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 840 ⟨3,2,2,0⟩
  [58859526,17104903,178520102,442507332,352518213] (by decide+kernel)
theorem nb4b(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,0,3,0⟩
  [60956678,69533703,706813989,528744486,1321214020,90177698,706936901] (by decide+kernel)
theorem nb4e(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 420 ⟨3,3,0,1⟩
  [31596550,6619143,90186757,58917894] (by decide+kernel)
theorem nb4a(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 840 ⟨4,1,1,1⟩
  [90316806,10813447,60826629,176234533,117638150,29622310,295830565,146802724] (by decide+kernel)
theorem nb4g(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 28 ⟨2,6,0,0⟩
  [35725319,12845064] (by decide+kernel)
theorem nb4d(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 280 ⟨3,4,1,0⟩
  [12845064,117448742,69402663] (by decide+kernel)
theorem nbk8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,2,2,0⟩
  [302063623,71565320,706748454,740491303,1761738822,1176567909,293601412] (by decide+kernel)
theorem force8_00000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 224 ⟨5,0,3,0⟩
  [69279751,35913736,117448742,268632103,589430854,469827685,148897924] (by decide+kernel)
theorem nbk7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,3,0,1⟩
  [102834183,14942216,167904263,119539718] (by decide+kernel)
theorem nbk6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 2016 ⟨5,1,1,1⟩
  [102834183,17039368,234889254,167904263,170065959,117442566,587333702,589365349,146800772,706806822,352322629] (by decide+kernel)
theorem nb4c(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 28 ⟨3,6,0,0⟩
  [4268040] (by decide+kernel)
theorem nb39(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 280 ⟨4,4,1,0⟩
  [4268040,18882599] (by decide+kernel)
theorem nb37(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 336 ⟨5,2,2,0⟩
  [4268040,35659815,16908359] (by decide+kernel)
theorem nb34(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 224 ⟨6,0,3,0⟩
  [29433864,354426919,251789383,119603302] (by decide+kernel)
theorem nb36(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 336 ⟨5,3,0,1⟩
  [6365192,4326408] (by decide+kernel)
theorem nb33(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 672 ⟨6,1,1,1⟩
  [23142408,33562663,21103624,35718183] (by decide+kernel)
theorem nb38(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 84 ⟨4,6,0,0⟩
  [4202505] (by decide+kernel)
theorem nb35(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 252 ⟨5,4,1,0⟩
  [4202505,6422569] (by decide+kernel)
theorem nbk5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 1008 ⟨6,2,2,0⟩
  [29368329,44171305,37814344] (by decide+kernel)
theorem nbk3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 96 ⟨7,0,3,0⟩
  [50339849,86114345,113311816,52428903] (by decide+kernel)
theorem nbk4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 504 ⟨6,3,0,1⟩
  [6299657,4260873] (by decide+kernel)
theorem nbk2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 864 ⟨7,1,1,1⟩
  [35659785,25232393,21102633,39846952] (by decide+kernel)
theorem nb45(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (D222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 4 8 ⟨0,0,3,0⟩
  [14696480,12722240,6553696] (by decide+kernel)
theorem nb44(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (D123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 4 24 ⟨0,1,1,1⟩
  [10502176,6301696,8463392,8528897,8593441,10748961] (by decide+kernel)
theorem nb43(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D1122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨0,2,2,0⟩
  [100679713,16851040,6488192,52568129,52633634,25493570] (by decide+kernel)
theorem nb4Z(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D0222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 16 ⟨1,0,3,0⟩
  [8462432,6488192] (by decide+kernel)
theorem nb42(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D1113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 36 ⟨0,3,0,1⟩
  [18948192,27533315,4391040,25175104,37758977,77734914,18877472,25494531] (by decide+kernel)
theorem nb4Y(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D0123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 72 ⟨1,1,1,1⟩
  [25182241,18948192,4391040,25175104,12593153,10488864,27337761] (by decide+kernel)
theorem nb41(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D11112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 10 ⟨0,4,1,0⟩
  [44056579,21176324,6357152,21102721,23396388,44236898,42205251] (by decide+kernel)
theorem nb4X(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D01122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨1,2,2,0⟩
  [25182211,18882657,52568099,50405442,12714113,35848290,25428035] (by decide+kernel)
theorem nb4T(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D00222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 80 ⟨2,0,3,0⟩
  [44056579,4260000,83894369,84025379,128000066,65142913,84082786,44302403] (by decide+kernel)
theorem nb4W(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D01113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨1,3,0,1⟩
  [10502147,6496260,8454304,18882657,16916515,25239618,14681216,14811265,4457476,8391682,52438050,10747971,33621089] (by decide+kernel)
theorem nb4S(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D00123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 720 ⟨2,1,1,1⟩
  [211828739,63119364,33620128,337649761,251732995,86122531,629219394,65012864,63045761,65274884,41946114,505422882,253952098,42205251,251724897] (by decide+kernel)
theorem nb40(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 1 ⟨0,6,0,0⟩
  [62930948,27467781,4587526] (by decide+kernel)
theorem nb4V(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 10 ⟨1,4,1,0⟩
  [104873988,19079173,10485952,107094052,44048482,37814433,125902915,17104933,44171394] (by decide+kernel)
theorem nb4R(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 120 ⟨2,2,2,0⟩
  [251674628,52633605,10485952,253894692,85991522,50397345,251732035,50659365,65142914] (by decide+kernel)
theorem nb4N(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 80 ⟨3,0,3,0⟩
  [125845508,27467781,10485952,128065572,37814433,125902915,25493541,65142914] (by decide+kernel)
theorem nb4Q(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 180 ⟨2,3,0,1⟩
  [188760068,77799429,190915588,75760645,41946115] (by decide+kernel)
theorem nb4M(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 1440 ⟨3,1,1,1⟩
  [1386233860,289611781,75497664,125903876,1258430500,251666530,379650209,1134633027,40109061,254083109,440533122,41946115,253764643,62915713] (by decide+kernel)
theorem nb4U(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 7 ⟨1,6,0,0⟩
  [60956678,12910599,176169989,90245125] (by decide+kernel)
theorem nb4P(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 70 ⟨2,4,1,0⟩
  [88219654,8716295,236987397,149159974,31457442,117508101,293797957,146866307,295829604] (by decide+kernel)
theorem nb4L(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨3,2,2,0⟩
  [178397190,35979271,704652293,178331685,411303974,176160930,354486277,883097669,736166019,1174536292] (by decide+kernel)
theorem nbm1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 280 ⟨4,0,3,0⟩
  [146939910,17104903,530653221,266600486,440410180,90177698,881000517,440467587,1029832804] (by decide+kernel)
theorem nb4K(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨3,3,0,1⟩
  [119676934,12910599,528491525,530653221,293798918,266600486,440410180,90177698,618727429,881000517,440467587,883032164,440404004,442565700] (by decide+kernel)
theorem nbm0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨4,1,1,1⟩
  [60956678,6619143,236987397,469835813,88342566,295706692,29360290,264308741,295895109,148963459,293732452,295830565,148899876,293667908] (by decide+kernel)
theorem nb4O(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 28 ⟨2,6,0,0⟩
  [35790855,12910600] (by decide+kernel)
theorem nb4J(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 280 ⟨3,4,1,0⟩
  [12910600,117514278,69468199] (by decide+kernel)
theorem nb4H(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 1680 ⟨4,2,2,0⟩
  [33693703,63242248,234954790,405012519,706748485,587399238] (by decide+kernel)
theorem nb4D(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 2240 ⟨5,0,3,0⟩
  [218243079,241500168,1763778598,1157890087,2113937477,1176698950,119537827] (by decide+kernel)
theorem nb4G(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 840 ⟨4,3,0,1⟩
  [19013639,15007752,119546886,84083719] (by decide+kernel)
theorem nb4C(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 504 ⟨5,1,1,1⟩
  [39985159,15007752,60826630,88154150,84083719,25428007,178390054,88082469] (by decide+kernel)
theorem nb4I(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 84 ⟨3,6,0,0⟩
  [39919624,17039369] (by decide+kernel)
theorem nb4F(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 420 ⟨4,4,1,0⟩
  [14753800,17039369,100671527,65208360] (by decide+kernel)
theorem nbl9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 336 ⟨5,2,2,0⟩
  [50405384,21233673,102768679,170065960,352452679,237043814,58720389] (by decide+kernel)
theorem nbl7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 672 ⟨6,0,3,0⟩
  [190914568,174325769,301998119,1132658728,2267152455,1761673318,530579589] (by decide+kernel)
theorem nbl8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 1008 ⟨5,3,0,1⟩
  [39919624,10747913,75629576,52430855] (by decide+kernel)
theorem nbl6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 2016 ⟨6,1,1,1⟩
  [102834184,29622281,201334823,188875784,253952040,100665351,755105863,706805862,176160901,706806823,352322630] (by decide+kernel)
theorem nb4E(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 84 ⟨4,6,0,0⟩
  [4268041] (by decide+kernel)
theorem nb4B(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 420 ⟨5,4,1,0⟩
  [4268041,14688296] (by decide+kernel)
theorem nb4z(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 336 ⟨6,2,2,0⟩
  [4268041,27271208,12714056] (by decide+kernel)
theorem nb4w(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 96 ⟨7,0,3,0⟩
  [16850953,153100328,113377352,52494439] (by decide+kernel)
theorem nb4y(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 504 ⟨6,3,0,1⟩
  [6365193,4326409] (by decide+kernel)
theorem nb4v(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 288 ⟨7,1,1,1⟩
  [10559497,12591144,8520713,14746664] (by decide+kernel)
theorem nb4A(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 210 ⟨5,6,0,0⟩
  [4202506] (by decide+kernel)
theorem nb4x(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 420 ⟨6,4,1,0⟩
  [4202506,6422570] (by decide+kernel)
theorem nbl5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 720 ⟨7,2,2,0⟩
  [16785418,27394090,21037129] (by decide+kernel)
theorem nbl3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 120 ⟨8,0,3,0⟩
  [62922762,115474474,146866249,65011816] (by decide+kernel)
theorem nbl4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 720 ⟨7,3,0,1⟩
  [6299658,4260874] (by decide+kernel)
theorem nbl2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 1080 ⟨8,1,1,1⟩
  [39854090,29426698,25296938,44041257] (by decide+kernel)
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
