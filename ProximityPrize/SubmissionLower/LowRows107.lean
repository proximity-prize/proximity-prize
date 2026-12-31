import ProximityPrize.SubmissionLower.Linear789
import ProximityPrize.SubmissionLower.SevenFlow0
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
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)

variable[CharP k 2130706433]
open Aster71.Bevel
/- Independent order-six derivative estimates -/
namespace LineEight
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
section
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00" t:max => (pd 0 (pd 0 t))
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD00001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))
local notation "PD0001" t:max => (pd 0 (pd 0 (pd 0 (pd 1 t))))
local notation "PD0002" t:max => (pd 0 (pd 0 (pd 0 (pd 2 t))))
local notation "PD001" t:max => (pd 0 (pd 0 (pd 1 t)))
local notation "PD0011" t:max => (pd 0 (pd 0 (pd 1 (pd 1 t))))
local notation "PD01" t:max => (pd 0 (pd 1 t))
local notation "PD011" t:max => (pd 0 (pd 1 (pd 1 t)))
local notation "PD11" t:max => (pd 1 (pd 1 t))
local notation "PD111" t:max => (pd 1 (pd 1 (pd 1 t)))
local notation "PD12" t:max => (pd 1 (pd 2 t))
local notation "PD123" t:max => (pd 1 (pd 2 (pd 3 t)))
local notation "PD22" t:max => (pd 2 (pd 2 t))
local notation "PD222" t:max => (pd 2 (pd 2 (pd 2 t)))
local notation "PL0" t:max => (partial_local 0 t)
local notation "PL00" t:max => (partial_local 0 (partial_local 0 t))
local notation "PL000003" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 t))))))
local notation "PL00001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t)))))
local notation "PL00002" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 t)))))
local notation "PL0001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t))))
local notation "PL1" t:max => (partial_local 1 t)
local notation "PL11" t:max => (partial_local 1 (partial_local 1 t))
local notation "PL2" t:max => (partial_local 2 t)
local notation "PL3" t:max => (partial_local 3 t)
-- End of the local derivative notation.

theorem plus1_123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 1-0)∣T (PD123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 1 0 12 ⟨0,1,1,1⟩
  [6292513] (by decide+kernel)

theorem plus3_123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 3-1)∣T (PD123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 3 1 24 ⟨0,1,1,1⟩
  [4195392,10552353] (by decide+kernel)

theorem plus5_123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 5-2)∣T (PD123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 2 24 ⟨0,1,1,1⟩
  [8397825,4196384,10617889] (by decide+kernel)

theorem plus10_123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-3)∣T (PD123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 3 12 ⟨0,1,1,1⟩
  [6307841,6365248,4203552,4269057,6359072,4333601,4326464,6489121] (by decide+kernel)

theorem plus2_0123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 0 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 2 1 24 ⟨1,1,1,1⟩
  [6292514] (by decide+kernel)

theorem plus4_0123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 4 2 288 ⟨1,1,1,1⟩
  [4194432,50333698,18940001,50332737,102827042] (by decide+kernel)

theorem plus6_0123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 0 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 3 72 ⟨1,1,1,1⟩
  [6357120,8389728,8519777,12584993,27329601] (by decide+kernel)

theorem plus3_00123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 3-2)∣T (PD00 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 3 2 144 ⟨2,1,1,1⟩
  [4260868,18875427] (by decide+kernel)

theorem plus5_00123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 5-3)∣T (PD00 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 3 144 ⟨2,1,1,1⟩
  [4194433,33562659,16779267,4326404,18940002,8519747,25166914,52495395] (by decide+kernel)

theorem plus4_000123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 4-3)∣T (PD000 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 4 3 240 ⟨3,1,1,1⟩
  [8455173,4325413,23069732] (by decide+kernel)

theorem plus6_000123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 6-4)∣T (PD000 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 4 480 ⟨3,1,1,1⟩
  [18948101,41945092,83894308,20971650,25297925,10682405,86048867,63045700,169935908,83887171] (by decide+kernel)

theorem plus5_0000123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 5-4)∣T (PD0000 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 4 360 ⟨4,1,1,1⟩
  [23076870,12649478,8519718,27264037] (by decide+kernel)

theorem plus6_00000123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 6-5)∣T (PD00000 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 5 504 ⟨5,1,1,1⟩
  [27271175,16843783,12714023,31458342] (by decide+kernel)

theorem plus1_222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 1-0)∣T (PD222 H):=
 sixEarned α β hi h [] True.intro 1 0 8 ⟨0,0,3,0⟩
  [6291552] (by decide+kernel)

theorem plus3_222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 3-1)∣T (PD222 H):=
 sixEarned α β hi h [] True.intro 3 1 8 ⟨0,0,3,0⟩
  [6357088] (by decide+kernel)

theorem plus5_222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 5-2)∣T (PD222 H):=
 sixEarned α β hi h [] True.intro 5 2 8 ⟨0,0,3,0⟩
  [12591168,6422624] (by decide+kernel)

theorem plus10_222(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-3)∣T (PD222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 3 8 ⟨0,0,3,0⟩
  [4197376,14747680,6488160,12715072] (by decide+kernel)

theorem plus2_0222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 2-1)∣T (pd 0 (PD222 H)):=
 sixEarned α β hi h [] True.intro 2 1 8 ⟨1,0,3,0⟩
  [6291553] (by decide+kernel)

theorem plus4_0222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (PD222 H)):=
 sixEarned α β hi h [] True.intro 4 2 32 ⟨1,0,3,0⟩
  [6291584] (by decide+kernel)

theorem plus6_0222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 6-3)∣T (pd 0 (PD222 H)):=
 sixEarned α β hi h [] True.intro 6 3 8 ⟨1,0,3,0⟩
  [12591169,6422625] (by decide+kernel)

theorem plus10_0222(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (PD222 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 8 ⟨1,0,3,0⟩
  [4197377,6488161,14747681,12715073] (by decide+kernel)

theorem plus3_00222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 3-2)∣T (PD00 (PD222 H)):=
 sixEarned α β hi h [] True.intro 3 2 8 ⟨2,0,3,0⟩
  [6291554,4259907] (by decide+kernel)

theorem plus5_00222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 5-3)∣T (PD00 (PD222 H)):=
 sixEarned α β hi h [] True.intro 5 3 16 ⟨2,0,3,0⟩
  [6291585,16785443,8454242,10616899] (by decide+kernel)

theorem plus4_000222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 4-3)∣T (PD000 (PD222 H)):=
 sixEarned α β hi h [] True.intro 4 3 80 ⟨3,0,3,0⟩
  [27394085,44040291,62980164] (by decide+kernel)

theorem plus6_000222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 6-4)∣T (PD000 (PD222 H)):=
 sixEarned α β hi h [] True.intro 6 4 160 ⟨3,0,3,0⟩
  [52502533,125837348,65011842,50528293,167837795,190971972] (by decide+kernel)

theorem plus5_0000222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 5-4)∣T (PD0000 (PD222 H)):=
 sixEarned α β hi h [] True.intro 5 4 40 ⟨4,0,3,0⟩
  [20979718,23199782,23068772,37814341] (by decide+kernel)

theorem plus6_00000222(hi:Raw.index H≤6) 
  (h:z^m∣T H):z^(min m 6-5)∣T (PD00000 (PD222 H)):=
 sixEarned α β hi h [] True.intro 6 5 56 ⟨5,0,3,0⟩
  [29368327,39976999,31457381,58785862] (by decide+kernel)

theorem plus2_1113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 2-1)∣T (PD111 (pd 3 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 2 1 6 ⟨0,3,0,1⟩
  [4260867] (by decide+kernel)

theorem plus4_1113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (PD111 (pd 3 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 2 12 ⟨0,3,0,1⟩
  [14682114,8520707] (by decide+kernel)

theorem plus6_1113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 6-3)∣T (PD111 (pd 3 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 3 12 ⟨0,3,0,1⟩
  [4259968,27272194,10486880,12584993,8586243] (by decide+kernel)

theorem plus3_01113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (PD01 (PD11 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 3 2 24 ⟨1,3,0,1⟩
  [4260868] (by decide+kernel)

theorem plus5_01113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (PD01 (PD11 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 3 12 ⟨1,3,0,1⟩
  [6293507,4326404] (by decide+kernel)

theorem plus4_001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (PD00 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 3 60 ⟨2,3,0,1⟩
  [4260869] (by decide+kernel)

theorem plus6_001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (PD00 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 4 120 ⟨2,3,0,1⟩
  [27336709,23070724,25297925] (by decide+kernel)

theorem plus5_0001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (PD000 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 4 120 ⟨3,3,0,1⟩
  [6299654,4260870] (by decide+kernel)

theorem plus6_00001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (PD0000 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 5 210 ⟨4,3,0,1⟩
  [6299655,4260871] (by decide+kernel)

theorem plus2_1122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 2-1)∣T (PD11 (PD22 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 2 1 4 ⟨0,2,2,0⟩
  [4259906] (by decide+kernel)

theorem plus4_1122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (PD11 (PD22 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 2 12 ⟨0,2,2,0⟩
  [10551393,12714050] (by decide+kernel)

theorem plus6_1122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 6-3)∣T (PD11 (PD22 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 3 24 ⟨0,2,2,0⟩
  [4259968,52437057,52502562,25362498] (by decide+kernel)

theorem plus3_01122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 3-2)∣T (PD011 (PD22 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 3 2 12 ⟨1,2,2,0⟩
  [4194402] (by decide+kernel)

theorem plus5_01122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (PD011 (PD22 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 3 12 ⟨1,2,2,0⟩
  [6291585,4259938] (by decide+kernel)

theorem plus4_001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 4-3)∣T (PD0011 (PD22 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 3 36 ⟨2,2,2,0⟩
  [4194403] (by decide+kernel)

theorem plus6_001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (PD0011 (PD22 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 4 360 ⟨2,2,2,0⟩
  [27336709,127934500,65011842,25362469,83951715] (by decide+kernel)

theorem plus5_0001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 5-4)∣T (PD00 (PD011 (PD22 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 4 360 ⟨3,2,2,0⟩
  [4202502,6422566,20971620] (by decide+kernel)

theorem plus10_0001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD00 (PD011 (PD22 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 6 840 ⟨3,2,2,0⟩
  [90316806,10813447,706749445,88080546,1233192965,1057038373,295764099,147062822,442507332,149028964,882903076,1763836965,1761674308] (by decide+kernel)

theorem plus6_00001122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 6-5)∣T (PD00 (PD0011 (PD22 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 5 840 ⟨4,2,2,0⟩
  [12591111,14811175,29360229] (by decide+kernel)

theorem plus10_0011112(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)(h1113:(PD111 (pd 3 H))=0)(h1122:(PD11 (PD22 H))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD00 (PD111 (PD12 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 6 20 ⟨2,4,1,0⟩
  [21110790,33563653,4194466,18941957,102834213,23330854,62922820,65142884,84082757] (by decide+kernel)

theorem plus10_000011112(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)(h1113:(PD111 (pd 3 H))=0)(h1122:(PD11 (PD22 H))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD0000 (PD111 (PD12 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 7 2520 ⟨4,4,1,0⟩
  [1134632968,230948873,603981831,3171025928,1509957671,3399680040,1585447045,9512812615,7753236582,8457880615,4227859526] (by decide+kernel)

theorem plus10_0111111(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)(h1113:(PD111 (pd 3 H))=0)(h1122:(PD11 (PD22 H))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD01 (PD11 (PD111 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 6 14 ⟨1,6,0,0⟩
  [90316806,42270727,354427909,90177698,176228357,704716837,293666947,149159974,442507332,149028964] (by decide+kernel)

theorem plus10_000111111(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(PD222 H)=0)(h123:(PD123 H)=0)(h1113:(PD111 (pd 3 H))=0)(h1122:(PD11 (PD22 H))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD000 (PD111 (PD111 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 7 56 ⟨3,6,0,0⟩
  [226566152,21233673,102762503,530711560,304095271,251854888,178258053,1059192903,939589734,1409352743,706741318] (by decide+kernel)

end
end LineEight

namespace LowRows
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
private theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
private theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem die1111111(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem die111112(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem die11122(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem die1222(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die2222(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die11113(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem die1123(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
private theorem die223(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
-- Digits read from left to right, outermost derivative first.
local notation "D0" x:max => pd 0 x
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D00" x:max => pd 0 (D0 x)
local notation "D01" x:max => pd 0 (D1 x)
local notation "D02" x:max => pd 0 (D2 x)
local notation "D03" x:max => pd 0 (D3 x)
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D33" x:max => pd 3 (D3 x)
local notation "D000" x:max => pd 0 (D00 x)
local notation "D001" x:max => pd 0 (D01 x)
local notation "D002" x:max => pd 0 (D02 x)
local notation "D003" x:max => pd 0 (D03 x)
local notation "D011" x:max => pd 0 (D11 x)
local notation "D012" x:max => pd 0 (D12 x)
local notation "D013" x:max => pd 0 (D13 x)
local notation "D022" x:max => pd 0 (D22 x)
local notation "D023" x:max => pd 0 (D23 x)
local notation "D033" x:max => pd 0 (D33 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D133" x:max => pd 1 (D33 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D223" x:max => pd 2 (D23 x)
local notation "D0000" x:max => pd 0 (D000 x)
local notation "D0001" x:max => pd 0 (D001 x)
local notation "D0002" x:max => pd 0 (D002 x)
local notation "D0003" x:max => pd 0 (D003 x)
local notation "D0011" x:max => pd 0 (D011 x)
local notation "D0012" x:max => pd 0 (D012 x)
local notation "D0013" x:max => pd 0 (D013 x)
local notation "D0022" x:max => pd 0 (D022 x)
local notation "D0023" x:max => pd 0 (D023 x)
local notation "D0033" x:max => pd 0 (D033 x)
local notation "D0111" x:max => pd 0 (D111 x)
local notation "D0112" x:max => pd 0 (D112 x)
local notation "D0113" x:max => pd 0 (D113 x)
local notation "D0122" x:max => pd 0 (D122 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0133" x:max => pd 0 (D133 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D0223" x:max => pd 0 (D223 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D1123" x:max => pd 1 (D123 x)
local notation "D1222" x:max => pd 1 (D222 x)
local notation "D00000" x:max => pd 0 (D0000 x)
local notation "D00001" x:max => pd 0 (D0001 x)
local notation "D00002" x:max => pd 0 (D0002 x)
local notation "D00003" x:max => pd 0 (D0003 x)
local notation "D00011" x:max => pd 0 (D0011 x)
local notation "D00012" x:max => pd 0 (D0012 x)
local notation "D00013" x:max => pd 0 (D0013 x)
local notation "D00022" x:max => pd 0 (D0022 x)
local notation "D00023" x:max => pd 0 (D0023 x)
local notation "D00033" x:max => pd 0 (D0033 x)
local notation "D00111" x:max => pd 0 (D0111 x)
local notation "D00112" x:max => pd 0 (D0112 x)
local notation "D00113" x:max => pd 0 (D0113 x)
local notation "D00122" x:max => pd 0 (D0122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01111" x:max => pd 0 (D1111 x)
local notation "D01112" x:max => pd 0 (D1112 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "P0" x:max => partial_local 0 x
local notation "P1" x:max => partial_local 1 x
local notation "P2" x:max => partial_local 2 x
local notation "P3" x:max => partial_local 3 x
local notation "P00" x:max => partial_local 0 (P0 x)
local notation "P01" x:max => partial_local 0 (P1 x)
local notation "P02" x:max => partial_local 0 (P2 x)
local notation "P03" x:max => partial_local 0 (P3 x)
local notation "P11" x:max => partial_local 1 (P1 x)
local notation "P12" x:max => partial_local 1 (P2 x)
local notation "P13" x:max => partial_local 1 (P3 x)
local notation "P22" x:max => partial_local 2 (P2 x)
local notation "P23" x:max => partial_local 2 (P3 x)
local notation "P33" x:max => partial_local 3 (P3 x)
local notation "P000" x:max => partial_local 0 (P00 x)
local notation "P001" x:max => partial_local 0 (P01 x)
local notation "P002" x:max => partial_local 0 (P02 x)
local notation "P003" x:max => partial_local 0 (P03 x)
local notation "P011" x:max => partial_local 0 (P11 x)
local notation "P012" x:max => partial_local 0 (P12 x)
local notation "P013" x:max => partial_local 0 (P13 x)
local notation "P022" x:max => partial_local 0 (P22 x)
local notation "P023" x:max => partial_local 0 (P23 x)
local notation "P033" x:max => partial_local 0 (P33 x)
local notation "P111" x:max => partial_local 1 (P11 x)
local notation "P112" x:max => partial_local 1 (P12 x)
local notation "P113" x:max => partial_local 1 (P13 x)
local notation "P122" x:max => partial_local 1 (P22 x)
local notation "P123" x:max => partial_local 1 (P23 x)
local notation "P133" x:max => partial_local 1 (P33 x)
local notation "P222" x:max => partial_local 2 (P22 x)
local notation "P223" x:max => partial_local 2 (P23 x)
local notation "P0000" x:max => partial_local 0 (P000 x)
local notation "P0001" x:max => partial_local 0 (P001 x)
local notation "P0002" x:max => partial_local 0 (P002 x)
local notation "P0003" x:max => partial_local 0 (P003 x)
local notation "P0011" x:max => partial_local 0 (P011 x)
local notation "P0012" x:max => partial_local 0 (P012 x)
local notation "P0013" x:max => partial_local 0 (P013 x)
local notation "P0022" x:max => partial_local 0 (P022 x)
local notation "P0023" x:max => partial_local 0 (P023 x)
local notation "P0033" x:max => partial_local 0 (P033 x)
local notation "P0111" x:max => partial_local 0 (P111 x)
local notation "P0112" x:max => partial_local 0 (P112 x)
local notation "P0113" x:max => partial_local 0 (P113 x)
local notation "P0122" x:max => partial_local 0 (P122 x)
local notation "P0123" x:max => partial_local 0 (P123 x)
local notation "P0133" x:max => partial_local 0 (P133 x)
local notation "P0222" x:max => partial_local 0 (P222 x)
local notation "P0223" x:max => partial_local 0 (P223 x)
local notation "P1111" x:max => partial_local 1 (P111 x)
local notation "P1112" x:max => partial_local 1 (P112 x)
local notation "P1113" x:max => partial_local 1 (P113 x)
local notation "P1122" x:max => partial_local 1 (P122 x)
local notation "P1123" x:max => partial_local 1 (P123 x)
local notation "P1222" x:max => partial_local 1 (P222 x)
local notation "P00000" x:max => partial_local 0 (P0000 x)
local notation "P00001" x:max => partial_local 0 (P0001 x)
local notation "P00002" x:max => partial_local 0 (P0002 x)
local notation "P00003" x:max => partial_local 0 (P0003 x)
local notation "P00011" x:max => partial_local 0 (P0011 x)
local notation "P00012" x:max => partial_local 0 (P0012 x)
local notation "P00013" x:max => partial_local 0 (P0013 x)
local notation "P00022" x:max => partial_local 0 (P0022 x)
local notation "P00023" x:max => partial_local 0 (P0023 x)
local notation "P00033" x:max => partial_local 0 (P0033 x)
local notation "P00111" x:max => partial_local 0 (P0111 x)
local notation "P00112" x:max => partial_local 0 (P0112 x)
local notation "P00113" x:max => partial_local 0 (P0113 x)
local notation "P00122" x:max => partial_local 0 (P0122 x)
local notation "P00123" x:max => partial_local 0 (P0123 x)
local notation "P00222" x:max => partial_local 0 (P0222 x)
local notation "P01111" x:max => partial_local 0 (P1111 x)
local notation "P01112" x:max => partial_local 0 (P1112 x)
local notation "P01113" x:max => partial_local 0 (P1113 x)
local notation "P11111" x:max => partial_local 1 (P1111 x)
local notation "P11112" x:max => partial_local 1 (P1112 x)
local infixl:55 " <+|> " => dvd_add
local notation "Rr" h:max => dvd_mul_of_dvd_right h _
local notation "Ll" n:max => dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m n)) _

theorem low10_222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (D222 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 8 ⟨0,0,3,0⟩
  [6553696,12722240,14696480] (by decide+kernel)

theorem low10_123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (D123 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 24 ⟨0,1,1,1⟩
  [10748961,8593441,8528897,10567681,8463392,10502176,6301696] (by decide+kernel)

theorem low10_11112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D11112 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 10 ⟨0,4,1,0⟩
  [23396388,21176324,42205251,44056579,44236898,125961282,128000066,253823010,251667490,41946114,21102721,6357152] (by decide+kernel)

theorem low10_01122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D01122 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 24 ⟨1,2,2,0⟩
  [25428035,52568099,25182211,35848290,52560962,100737090,100730914,102769698,18877442,12714113,18882657] (by decide+kernel)

theorem low10_00222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D00222 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 8 ⟨2,0,3,0⟩
  [6488162,12715074,14747682,4197378] (by decide+kernel)

theorem low10_01113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D01113 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 120 ⟨1,3,0,1⟩
  [21234692,23273476,128188483,251797539,127942659,251854946,251790402,631316546,757139490,754983970,125832194,190972033,167838817,83894369,50397344,65012864] (by decide+kernel)

theorem low10_00123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D00123 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 240 ⟨2,1,1,1⟩
  [23331844,21176324,44302403,84025379,83960835,127942659,84082786,84018242,211886146,337709090,335553570,41946114,65142913,83952737,16842912,23069824] (by decide+kernel)

end LowRows
end Triple
end Aster71.Contact
end
end SlopeRows
