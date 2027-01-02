import ProximityPrize.SubmissionLower.KioskDrive20
import ProximityPrize.SubmissionLower.KioskLane20
import ProximityPrize.SubmissionLower.ServeC10x20
import ProximityPrize.SubmissionLower.ServeC12x20
import ProximityPrize.SubmissionLower.ServeC14x20
import ProximityPrize.SubmissionLower.ServeC16x20
import ProximityPrize.SubmissionLower.ServeC17x20
import ProximityPrize.SubmissionLower.ServeC18x20
import ProximityPrize.SubmissionLower.ServeC19x20
import ProximityPrize.SubmissionLower.ServeC20x20
import ProximityPrize.SubmissionLower.ServeC21x20
import ProximityPrize.SubmissionLower.ServeC22x20
import ProximityPrize.SubmissionLower.ServeC24x20
import ProximityPrize.SubmissionLower.ServeC25x20
import ProximityPrize.SubmissionLower.ServeC26x20
import ProximityPrize.SubmissionLower.ServeC27x20
import ProximityPrize.SubmissionLower.ServeC28x20
import ProximityPrize.SubmissionLower.ServeC29x20
import ProximityPrize.SubmissionLower.ServeC30x20
import ProximityPrize.SubmissionLower.ServeC31x20
import ProximityPrize.SubmissionLower.ServeC33x20
import ProximityPrize.SubmissionLower.ServeC35x20
import ProximityPrize.SubmissionLower.ServeC36x20
import ProximityPrize.SubmissionLower.ServeC38x20
import ProximityPrize.SubmissionLower.ServeC7x20
import ProximityPrize.SubmissionLower.ServeC9x20
import ProximityPrize.SubmissionLower.ServeEA23x20
import ProximityPrize.SubmissionLower.StreetBooks20
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option maxHeartbeats 220000000
set_option maxRecDepth 65536
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW.Mixed.dQE.kRE
open baw.avW baw.Lift baw.Lift.d3g
open abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e ahk.Certificate.a9e.Section
open scoped Classical
theorem kRN(A:kRJ kRL 1086)(D:kRJ kRM 900)
  (T:kRJ kRS 0)
  {r:I→K}{g:a5j}{t:Finset K}{B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K}(c:Chord r g t B V F a w)
  (hn:264940000000000000=t.card)(hm:∀z∈t,178276≤(marks r (g z)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144):False:=by
 let k:=B.natDegree+a
 let v:=d3i B
 have hk:1097≤k:=by unfold k;omega
 have hu':k≤1144:=hu
 obtain⟨hv,lift⟩:=d3j c hl hu
 change v≤k at hv
 have prove (p:Bracket) (ok:p.bgn) (rate:p.aeQ k v):p.aCO g w t k v:=by
  have hd:=ok.2.1
  have hc:2*k≤p.cost k:=by unfold Bracket.cost;omega
  have hp:dQC g w t k (aav k v) (p.cost k):=by
   exact lift _ _ (by omega) rate.1 (by unfold aav Bracket.cost;omega) (by unfold aav;omega)
  exact⟨ok,rate,dZQ _ _ hm hp (kRP hk hu') hc⟩
 have choose:(1086≤v∧kRL.aeQ k v)∨(900≤v∧kRM.aeQ k v)∨kRS.aeQ k v:=by
  unfold Bracket.aeQ Bracket.cost kRL kRM kRS aav
  dsimp only
  omega
 obtain⟨ha,hb,hc⟩:=kRR
 rcases choose with h|h|h
 · exact A c hn hm hl hu h.1 (prove _ ha h.2)
 · exact D c hn hm hl hu h.1 (prove _ hb h.2)
 · exact T c hn hm hl hu (Nat.zero_le _) (prove _ hc h)
theorem kRO(A: @kRK ⟨0⟩ (bp0 :: kRQ))
  (D: @kRK ⟨1⟩ (bp0 :: kRQ))
  (T: @kRK ⟨2⟩ (bp0 :: kRQ))
  {r:I→K}{g:a5j}{t:Finset K}{B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K}(c:Chord r g t B V F a w)
  (hn:264940000000000000=t.card)(hm:∀z∈t,178276≤(marks r (g z)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144):False:=
 kRN (@kRK.j4q ⟨0⟩ A) (@kRK.j4q ⟨1⟩ D)
  (@kRK.j4q ⟨2⟩ T) c hn hm hl hu
end baw.avW.Mixed.dQE.kRE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA0x20:bpB:=⟨0⟩
theorem tUX:kR0 bp0 bpH:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tUV:kRX.kR3 bp0 bpH fFa fE5 2484660193419473327=true:=by decide+kernel
theorem tUU:kRB bp0 bpH 0 (kRX.score fE5 fFa):=
 kRB.build tfX tfY tfZ tf0 tf1 tf2 tFW tBy sUN sUK sUL sGx sGy sGz sUM
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tUW:kRZ bp0 0:=
 ⟨_,_,_,_,_,_,tUX,bpI,tUV,tUU⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA1x20:bpB:=⟨0⟩
theorem tVF:kR0 bp1 bqU:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVD:kRX.kR3 bp1 bqU fGv fGt 2545868738961201475=true:=by decide+kernel
theorem tVC:kRB bp1 bqU 0 (kRX.score fGt fGv):=
 kRB.build th8 th9 tia tib tic tie tGi tBU sWd sWa sWb sHB sHC sHD sWc
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVE:kRZ bp1 0:=
 ⟨_,_,_,_,_,_,tVF,bqV,tVD,tVC⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA2x20:bpB:=⟨0⟩
theorem tWE:kR0 bp2 brT:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tWC:kRX.kR3 bp2 brT fH3 fH1 2547758344917459328=true:=by decide+kernel
theorem tWB:kRB bp2 brT 0 (kRX.score fH1 fH3):=
 kRB.build tiK tiL tiM tiN tiO tiP tGo tB0 sWB sWy sWz sHT sHU sHV sWA
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tWD:kRZ bp2 0:=
 ⟨_,_,_,_,_,_,tWE,brU,tWC,tWB⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA3x20:bpB:=⟨0⟩
theorem tXK:kR0 bp3 btL:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXI:kRX.kR3 bp3 btL fJM fJK 2544642873927686848=true:=by decide+kernel
theorem tXH:kRB bp3 btL 0 (kRX.score fJK fJM):=
 kRB.build tjk tjl tjm tjn tjo tjp tGu tB6 sWZ sWW sWX sIb sIc sId sWY
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tXJ:kRZ bp3 0:=
 ⟨_,_,_,_,_,_,tXK,btM,tXI,tXH⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA4x20:bpB:=⟨0⟩
theorem tXO:kR0 bp4 btW:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXM:kRX.kR3 bp4 btW fJP fJN 2548112400019047232=true:=by decide+kernel
theorem tXL:kRB bp4 btW 0 (kRX.score fJN fJP):=
 kRB.build tjw tjx tjy tjz tjA tjB tGw tB8 sW7 sW4 sW5 sIh sIi sIj sW6
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tXN:kRZ bp4 0:=
 ⟨_,_,_,_,_,_,tXO,btX,tXM,tXL⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA5x20:bpB:=⟨0⟩
theorem tXS:kR0 bp5 buc:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXQ:kRX.kR3 bp5 buc fJS fJQ 2550129343967696184=true:=by decide+kernel
theorem tXP:kRB bp5 buc 0 (kRX.score fJQ fJS):=
 kRB.build tjI tjJ tjK tjL tjM tjN tGy tCa sXf sXc sXd sIn sIo sIp sXe
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tXR:kRZ bp5 0:=
 ⟨_,_,_,_,_,_,tXS,bud,tXQ,tXP⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA6x20:bpB:=⟨0⟩
theorem tXW:kR0 bp6 buv:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXU:kRX.kR3 bp6 buv fJV fJT 2547881048597243046=true:=by decide+kernel
theorem tXT:kRB bp6 buv 0 (kRX.score fJT fJV):=
 kRB.build tjU tjV tjW tjX tjY tjZ tGA tCc sXn sXk sXl sIt sIu sIv sXm
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tXV:kRZ bp6 0:=
 ⟨_,_,_,_,_,_,tXW,buw,tXU,tXT⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA7x20:bpB:=⟨0⟩
theorem tX0:kR0 bp7 buI:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXY:kRX.kR3 bp7 buI fJY fJW 2547775343707759767=true:=by decide+kernel
theorem tXX:kRB bp7 buI 0 (kRX.score fJW fJY):=
 kRB.build tj6 tj7 tj8 tj9 tka tkb tGC tCe sXv sXs sXt sIz sIA sIB sXu
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tXZ:kRZ bp7 0:=
 ⟨_,_,_,_,_,_,tX0,buJ,tXY,tXX⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA8x20:bpB:=⟨0⟩
theorem tX4:kR0 bp8 buY:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tX2:kRX.kR3 bp8 buY fJ1 fJZ 2547580737546775462=true:=by decide+kernel
theorem tX1:kRB bp8 buY 0 (kRX.score fJZ fJ1):=
 kRB.build tki tkj tkk tkl tkm tkn tGE tCg sXD sXA sXB sIF sIG sIH sXC
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tX3:kRZ bp8 0:=
 ⟨_,_,_,_,_,_,tX4,buZ,tX2,tX1⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA9x20:bpB:=⟨0⟩
theorem tX8:kR0 bp9 bvb:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tX6:kRX.kR3 bp9 bvb fJ4 fJ2 2548045783216850367=true:=by decide+kernel
theorem tX5:kRB bp9 bvb 0 (kRX.score fJ2 fJ4):=
 kRB.build tku tkv tkw tkx tky tkz tGG tCi sXL sXI sXJ sIL sIM sIN sXK
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tX7:kRZ bp9 0:=
 ⟨_,_,_,_,_,_,tX8,bvc,tX6,tX5⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA10x20:bpB:=⟨0⟩
theorem tU1:kR0 bpJ bpN:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tUZ:kRX.kR3 bpJ bpN fFi fFb 2546748444638754133=true:=by decide+kernel
theorem tUY:kRB bpJ bpN 0 (kRX.score fFb fFi):=
 kRB.build tf9 tga tgb tgc tgd tge tFY tBA sUV sUS sUT sGD sGE sGF sUU
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tU0:kRZ bpJ 0:=
 ⟨_,_,_,_,_,_,tU1,bpO,tUZ,tUY⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA11x20:bpB:=⟨0⟩
theorem tU5:kR0 bpP bpT:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tU3:kRX.kR3 bpP bpT fFq fFj 2542196463006385066=true:=by decide+kernel
theorem tU2:kRB bpP bpT 0 (kRX.score fFj fFq):=
 kRB.build tgl tgm tgn tgo tgp tgq tF0 tBC sU3 sU0 sU1 sGJ sGK sGL sU2
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tU4:kRZ bpP 0:=
 ⟨_,_,_,_,_,_,tU5,bpU,tU3,tU2⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA12x20:bpB:=⟨0⟩
theorem tU9:kR0 bpV bpZ:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tU7:kRX.kR3 bpV bpZ fFy fFr 2542609612371104645=true:=by decide+kernel
theorem tU6:kRB bpV bpZ 0 (kRX.score fFr fFy):=
 kRB.build tgy tgz tgA tgB tgC tgD tF2 tBE sVb sU8 sU9 sGP sGQ sGR sVa
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tU8:kRZ bpV 0:=
 ⟨_,_,_,_,_,_,tU9,bqa,tU7,tU6⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA13x20:bpB:=⟨0⟩
theorem tVd:kR0 bqb bqf:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVb:kRX.kR3 bqb bqf fFG fFz 2547415119666368390=true:=by decide+kernel
theorem tVa:kRB bqb bqf 0 (kRX.score fFz fFG):=
 kRB.build tgK tgL tgM tgN tgO tgP tF4 tBG sVj sVg sVh sGV sGW sGX sVi
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVc:kRZ bqb 0:=
 ⟨_,_,_,_,_,_,tVd,bqg,tVb,tVa⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA14x20:bpB:=⟨0⟩
theorem tVh:kR0 bqh bql:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVf:kRX.kR3 bqh bql fFO fFH 2555451833512027764=true:=by decide+kernel
theorem tVe:kRB bqh bql 0 (kRX.score fFH fFO):=
 kRB.build tgW tgX tgY tgZ tg0 tg1 tF6 tBI sVr sVo sVp sG1 sG2 sG3 sVq
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVg:kRZ bqh 0:=
 ⟨_,_,_,_,_,_,tVh,bqm,tVf,tVe⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA15x20:bpB:=⟨0⟩
theorem tVl:kR0 bqn bqr:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVj:kRX.kR3 bqn bqr fFW fFP 2556327973379970449=true:=by decide+kernel
theorem tVi:kRB bqn bqr 0 (kRX.score fFP fFW):=
 kRB.build tg8 tg9 tha thb thc the tF8 tBK sVz sVw sVx sG7 sG8 sG9 sVy
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVk:kRZ bqn 0:=
 ⟨_,_,_,_,_,_,tVl,bqs,tVj,tVi⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA16x20:bpB:=⟨0⟩
theorem tVp:kR0 bqt bqx:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVn:kRX.kR3 bqt bqx fF4 fFX 2563835497906232936=true:=by decide+kernel
theorem tVm:kRB bqt bqx 0 (kRX.score fFX fF4):=
 kRB.build thl thn tho thp thq thr tGa tBM sVH sVE sVF sHd sHe sHf sVG
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVo:kRZ bqt 0:=
 ⟨_,_,_,_,_,_,tVp,bqy,tVn,tVm⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA17x20:bpB:=⟨0⟩
theorem tVt:kR0 bqz bqD:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVr:kRX.kR3 bqz bqD fGc fF5 2556431740413277540=true:=by decide+kernel
theorem tVq:kRB bqz bqD 0 (kRX.score fF5 fGc):=
 kRB.build thy thz thA thB thC thD tGc tBO sVP sVM sVN sHj sHk sHl sVO
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVs:kRZ bqz 0:=
 ⟨_,_,_,_,_,_,tVt,bqE,tVr,tVq⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA18x20:bpB:=⟨0⟩
theorem tVx:kR0 bqF bqJ:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVv:kRX.kR3 bqF bqJ fGk fGd 2557881221304495607=true:=by decide+kernel
theorem tVu:kRB bqF bqJ 0 (kRX.score fGd fGk):=
 kRB.build thK thL thM thN thO thP tGe tBQ sVX sVU sVV sHp sHq sHr sVW
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVw:kRZ bqF 0:=
 ⟨_,_,_,_,_,_,tVx,bqK,tVv,tVu⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA19x20:bpB:=⟨0⟩
theorem tVB:kR0 bqL bqP:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVz:kRX.kR3 bqL bqP fGs fGl 2557469457423994039=true:=by decide+kernel
theorem tVy:kRB bqL bqP 0 (kRX.score fGl fGs):=
 kRB.build thW thX thY thZ th0 th1 tGg tBS sV5 sV2 sV3 sHv sHw sHx sV4
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVA:kRZ bqL 0:=
 ⟨_,_,_,_,_,_,tVB,bqQ,tVz,tVy⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA20x20:bpB:=⟨0⟩
theorem tVM:kR0 bqW bq0:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVI:kRX.kR3 bqW bq0 fGF fGw 2556362170415024014=true :=Kq
theorem tVG:kRB bqW bq0 2 (kRX.score fGw fGF):=
 kRB.build s9D s9E s9F s9G s9H s9I tEU tAw sQF sQC sQD sDp sDq sDr sQE
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tVK:kRZ bqW 2:=
 ⟨_,_,_,_,_,_,tVM,bq1,tVI,tVG⟩
theorem tVJ:kRX.kR3 bqW bq0 fGG fGx 2556766282781501047=true :=Kq
theorem tVH:kRB bqW bq0 1 (kRX.score fGx fGG):=
 kRB.build tc1 tc2 tc3 tc4 tc5 tc6 tFq tA2 sSJ sSG sSH sEZ sE0 sE1 sSI
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tVL:kRZ bqW 1:=
 ⟨_,_,_,_,_,_,tVM,bq1,tVJ,tVH⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA21x20:bpB:=⟨0⟩
theorem tVQ:kR0 bq2 bq6:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVO:kRX.kR3 bq2 bq6 fGO fGH 2556706777342882430=true:=by decide+kernel
theorem tVN:kRB bq2 bq6 0 (kRX.score fGH fGO):=
 kRB.build til tim tin tio tiq tir tGk tBW sWl sWi sWj sHH sHI sHJ sWk
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVP:kRZ bq2 0:=
 ⟨_,_,_,_,_,_,tVQ,bq7,tVO,tVN⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA22x20:bpB:=⟨0⟩
theorem tVU:kR0 bq8 brd:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVS:kRX.kR3 bq8 brd fGW fGP 2558280156110147834=true:=by decide+kernel
theorem tVR:kRB bq8 brd 0 (kRX.score fGP fGW):=
 kRB.build tiy tiz tiA tiB tiC tiD tGm tBY sWt sWq sWr sHN sHO sHP sWs
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tVT:kRZ bq8 0:=
 ⟨_,_,_,_,_,_,tVU,bre,tVS,tVR⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeEA23x20:bpB:=⟨0⟩
theorem t3M:kR0 bxz bCF:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3K:kRX.kR3 bxz bCF fQa fP8 2546647161848675920=true:=by decide+kernel
theorem t3J:kRB bxz bCF 1 (kRX.score fP8 fQa):=
 kRB.build tdc tdf tdg tdh tdi tdj tFs tA4 sSR sSO sSP sE5 sE6 sE7 sSQ
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3L:kRZ bxz 1:=
 ⟨_,_,_,_,_,_,t3M,bCG,t3K,t3J⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeDA23x20:bpB:=⟨0⟩
theorem t3I:kR0 bxz bCB:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3G:kRX.kR3 bxz bCB fPK fPI 2540733935115433634=true:=by decide+kernel
theorem t3F:kRB bxz bCB 2 (kRX.score fPI fPK):=
 kRB.build s9P s9Q s9R s9S s9T s9U tEW tAy sQN sQK sQL sDx sDy sDz sQM
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3H:kRZ bxz 2:=
 ⟨_,_,_,_,_,_,t3I,bCC,t3G,t3F⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA24x20:bpB:=⟨0⟩
theorem tV1:kR0 brf brj:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tVX:kRX.kR3 brf brj fG6 fGX 2541894759989690114=true :=Kq
theorem tVV:kRB brf brj 2 (kRX.score fGX fG6):=
 kRB.build tad tae taf tah tai taj tEY tAA sQV sQS sQT sDD sDE sDF sQU
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tVZ:kRZ brf 2:=
 ⟨_,_,_,_,_,_,tV1,brk,tVX,tVV⟩
theorem tVY:kRX.kR3 brf brj fG7 fGY 2544591071468727308=true :=Kq
theorem tVW:kRB brf brj 1 (kRX.score fGY fG7):=
 kRB.build tdq tdr tds tdt tdu tdv tFu tA6 sSZ sSW sSX sFb sFc sFd sSY
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tV0:kRZ brf 1:=
 ⟨_,_,_,_,_,_,tV1,brk,tVY,tVW⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA25x20:bpB:=⟨0⟩
theorem tV8:kR0 brl brp:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tV4:kRX.kR3 brl brp fHh fG8 2542198968606707090=true :=Kq
theorem tV2:kRB brl brp 2 (kRX.score fG8 fHh):=
 kRB.build tas tat tav taw tay taz tE0 tAC sQ3 sQ0 sQ1 sDJ sDK sDL sQ2
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tV6:kRZ brl 2:=
 ⟨_,_,_,_,_,_,tV8,brq,tV4,tV2⟩
theorem tV5:kRX.kR3 brl brp fHi fG9 2544827894559493356=true :=Kq
theorem tV3:kRB brl brp 1 (kRX.score fG9 fHi):=
 kRB.build tdB tdC tdD tdE tdF tdG tFw tA8 sS7 sS4 sS5 sFh sFi sFj sS6
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tV7:kRZ brl 1:=
 ⟨_,_,_,_,_,_,tV8,brq,tV5,tV3⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA26x20:bpB:=⟨0⟩
theorem tWf:kR0 brr brv:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tWb:kRX.kR3 brr brv fHs fHj 2554814876063395219=true :=Kq
theorem tV9:kRB brr brv 2 (kRX.score fHj fHs):=
 kRB.build taG taH taI taJ taK taL tE2 tAE sRb sQ8 sQ9 sDP sDQ sDR sRa
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWd:kRZ brr 2:=
 ⟨_,_,_,_,_,_,tWf,brw,tWb,tV9⟩
theorem tWc:kRX.kR3 brr brv fHt fHk 2561372726013538332=true :=Kq
theorem tWa:kRB brr brv 1 (kRX.score fHk fHt):=
 kRB.build tdM tdN tdO tdP tdQ tdR tFy tBa sTf sTc sTd sFn sFo sFp sTe
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWe:kRZ brr 1:=
 ⟨_,_,_,_,_,_,tWf,brw,tWc,tWa⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA27x20:bpB:=⟨0⟩
theorem tWm:kR0 brx brB:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tWi:kRX.kR3 brx brB fHD fHu 2547237944899182378=true :=Kq
theorem tWg:kRB brx brB 2 (kRX.score fHu fHD):=
 kRB.build taS taT taU taV taW taX tE4 tAG sRj sRg sRh sDV sDW sDX sRi
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWk:kRZ brx 2:=
 ⟨_,_,_,_,_,_,tWm,brC,tWi,tWg⟩
theorem tWj:kRX.kR3 brx brB fHE fHv 2545184175638893331=true :=Kq
theorem tWh:kRB brx brB 1 (kRX.score fHv fHE):=
 kRB.build tdX tdY tdZ td0 td1 td2 tFA tBc sTn sTk sTl sFt sFu sFv sTm
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWl:kRZ brx 1:=
 ⟨_,_,_,_,_,_,tWm,brC,tWj,tWh⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA28x20:bpB:=⟨0⟩
theorem tWt:kR0 brD brH:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tWp:kRX.kR3 brD brH fHO fHF 2545705637536525055=true :=Kq
theorem tWn:kRB brD brH 2 (kRX.score fHF fHO):=
 kRB.build ta4 ta5 ta6 ta7 ta8 ta9 tE6 tAI sRr sRo sRp sD1 sD2 sD3 sRq
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWr:kRZ brD 2:=
 ⟨_,_,_,_,_,_,tWt,brI,tWp,tWn⟩
theorem tWq:kRX.kR3 brD brH fHP fHG 2545176214183295550=true :=Kq
theorem tWo:kRB brD brH 1 (kRX.score fHG fHP):=
 kRB.build td8 td9 tea teb tec tef tFC tBe sTv sTs sTt sFz sFA sFB sTu
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWs:kRZ brD 1:=
 ⟨_,_,_,_,_,_,tWt,brI,tWq,tWo⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA29x20:bpB:=⟨0⟩
theorem tWA:kR0 brJ brN:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tWw:kRX.kR3 brJ brN fHZ fHQ 2543998279989427966=true :=Kq
theorem tWu:kRB brJ brN 2 (kRX.score fHQ fHZ):=
 kRB.build tbg tbh tbi tbj tbk tbl tE8 tAK sRz sRw sRx sD7 sD8 sD9 sRy
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWy:kRZ brJ 2:=
 ⟨_,_,_,_,_,_,tWA,brO,tWw,tWu⟩
theorem tWx:kRX.kR3 brJ brN fH0 fHR 2543329625065564226=true :=Kq
theorem tWv:kRB brJ brN 1 (kRX.score fHR fH0):=
 kRB.build tem ten teo tep teq ter tFE tBg sTD sTA sTB sFF sFG sFH sTC
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWz:kRZ brJ 1:=
 ⟨_,_,_,_,_,_,tWA,brO,tWx,tWv⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA30x20:bpB:=⟨0⟩
theorem tWL:kR0 brV brZ:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tWH:kRX.kR3 brV brZ fId fH4 2529059945188572032=true :=Kq
theorem tWF:kRB brV brZ 2 (kRX.score fH4 fId):=
 kRB.build tbs tbt tbu tbv tbw tbx tFa tAM sRH sRE sRF sEd sEe sEf sRG
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWJ:kRZ brV 2:=
 ⟨_,_,_,_,_,_,tWL,br0,tWH,tWF⟩
theorem tWI:kRX.kR3 brV brZ fIe fH5 2535822154686510019=true :=Kq
theorem tWG:kRB brV brZ 1 (kRX.score fH5 fIe):=
 kRB.build tex tey tez teA teB teC tFG tBi sTL sTI sTJ sFL sFM sFN sTK
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWK:kRZ brV 1:=
 ⟨_,_,_,_,_,_,tWL,br0,tWI,tWG⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA31x20:bpB:=⟨0⟩
theorem tWS:kR0 br2 br6:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tWO:kRX.kR3 br2 br6 fIo fIf 2557949638863062645=true :=Kq
theorem tWM:kRB br2 br6 2 (kRX.score fIf fIo):=
 kRB.build tbE tbF tbG tbH tbI tbJ tFc tAO sRP sRM sRN sEj sEk sEl sRO
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWQ:kRZ br2 2:=
 ⟨_,_,_,_,_,_,tWS,br7,tWO,tWM⟩
theorem tWP:kRX.kR3 br2 br6 fIp fIg 2555735547545538669=true :=Kq
theorem tWN:kRB br2 br6 1 (kRX.score fIg fIp):=
 kRB.build teI teJ teK teL teM teN tFI tBk sTT sTQ sTR sFR sFS sFT sTS
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWR:kRZ br2 1:=
 ⟨_,_,_,_,_,_,tWS,br7,tWP,tWN⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA32x20:bpB:=⟨0⟩
theorem tWZ:kR0 br9 bsd:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tWV:kRX.kR3 br9 bsd fIz fIq 2548208152874574553=true :=Kq
theorem tWT:kRB br9 bsd 2 (kRX.score fIq fIz):=
 kRB.build tbQ tbR tbS tbT tbU tbV tFe tAQ sRX sRU sRV sEp sEq sEr sRW
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWX:kRZ br9 2:=
 ⟨_,_,_,_,_,_,tWZ,bse,tWV,tWT⟩
theorem tWW:kRX.kR3 br9 bsd fIA fIr 2543187792180429762=true :=Kq
theorem tWU:kRB br9 bsd 1 (kRX.score fIr fIA):=
 kRB.build teT teU teV teW teX teY tFK tBm sT1 sTY sTZ sFX sFY sFZ sT0
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tWY:kRZ br9 1:=
 ⟨_,_,_,_,_,_,tWZ,bse,tWW,tWU⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA33x20:bpB:=⟨0⟩
theorem tW6:kR0 bsf bsj:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tW2:kRX.kR3 bsf bsj fIK fIB 2554831376284668689=true :=Kq
theorem tW0:kRB bsf bsj 2 (kRX.score fIB fIK):=
 kRB.build tb2 tb3 tb4 tb5 tb6 tb7 tFg tAS sR5 sR2 sR3 sEv sEw sEx sR4
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tW4:kRZ bsf 2:=
 ⟨_,_,_,_,_,_,tW6,bsk,tW2,tW0⟩
theorem tW3:kRX.kR3 bsf bsj fIL fIC 2555186803185921561=true :=Kq
theorem tW1:kRB bsf bsj 1 (kRX.score fIC fIL):=
 kRB.build te4 te5 te6 te7 te8 te9 tFM tBo sT9 sT6 sT7 sF3 sF4 sF5 sT8
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tW5:kRZ bsf 1:=
 ⟨_,_,_,_,_,_,tW6,bsk,tW3,tW1⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA34x20:bpB:=⟨0⟩
theorem tXa:kR0 bsq bsu:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tW8:kRX.kR3 bsq bsu fIT fIM 2530466375332621987=true:=by decide+kernel
theorem tW7:kRB bsq bsu 0 (kRX.score fIM fIT):=
 kRB.build tiW tiX tiY tiZ ti0 ti1 tGq tB2 sWJ sWG sWH sHZ sH0 sH1 sWI
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tW9:kRZ bsq 0:=
 ⟨_,_,_,_,_,_,tXa,bsv,tW8,tW7⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA35x20:bpB:=⟨0⟩
theorem tXh:kR0 bsE bsI:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXd:kRX.kR3 bsE bsI fI3 fIU 2533976838860319567=true :=Kq
theorem tXb:kRB bsE bsI 2 (kRX.score fIU fI3):=
 kRB.build tce tcf tcg tch tci tcj tFi tAU sSd sSa sSb sEB sEC sED sSc
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tXf:kRZ bsE 2:=
 ⟨_,_,_,_,_,_,tXh,bsJ,tXd,tXb⟩
theorem tXe:kRX.kR3 bsE bsI fI4 fIV 2534505544278804166=true :=Kq
theorem tXc:kRB bsE bsI 1 (kRX.score fIV fI4):=
 kRB.build tff tfg tfh tfi tfj tfk tFO tBq sUh sUe sUf sF9 sGa sGb sUg
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tXg:kRZ bsE 1:=
 ⟨_,_,_,_,_,_,tXh,bsJ,tXe,tXc⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA36x20:bpB:=⟨0⟩
theorem tXo:kR0 bsL bsP:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXk:kRX.kR3 bsL bsP fJe fI5 2531295982497488976=true :=Kq
theorem tXi:kRB bsL bsP 2 (kRX.score fI5 fJe):=
 kRB.build tcq tcr tcs tct tcu tcv tFk tAW sSl sSi sSj sEH sEI sEJ sSk
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tXm:kRZ bsL 2:=
 ⟨_,_,_,_,_,_,tXo,bsQ,tXk,tXi⟩
theorem tXl:kRX.kR3 bsL bsP fJf fI6 2534328884469007024=true :=Kq
theorem tXj:kRB bsL bsP 1 (kRX.score fI6 fJf):=
 kRB.build tfq tfr tfs tft tfu tfv tFQ tBs sUp sUm sUn sGf sGg sGh sUo
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tXn:kRZ bsL 1:=
 ⟨_,_,_,_,_,_,tXo,bsQ,tXl,tXj⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA37x20:bpB:=⟨0⟩
theorem tXv:kR0 bsW bs0:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXr:kRX.kR3 bsW bs0 fJp fJg 2530852326265178281=true :=Kq
theorem tXp:kRB bsW bs0 2 (kRX.score fJg fJp):=
 kRB.build tcC tcD tcE tcG tcH tcI tFm tAY sSt sSq sSr sEN sEO sEP sSs
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tXt:kRZ bsW 2:=
 ⟨_,_,_,_,_,_,tXv,bs1,tXr,tXp⟩
theorem tXs:kRX.kR3 bsW bs0 fJq fJh 2535132977517118191=true :=Kq
theorem tXq:kRB bsW bs0 1 (kRX.score fJh fJq):=
 kRB.build tfB tfC tfD tfE tfF tfG tFS tBu sUx sUu sUv sGl sGm sGn sUw
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tXu:kRZ bsW 1:=
 ⟨_,_,_,_,_,_,tXv,bs1,tXs,tXq⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA38x20:bpB:=⟨0⟩
theorem tXC:kR0 bs7 btb:=
 kR0.checked Kq (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXy:kRX.kR3 bs7 btb fJA fJr 2531481936696272677=true :=Kq
theorem tXw:kRB bs7 btb 2 (kRX.score fJr fJA):=
 kRB.build tcP tcQ tcR tcS tcT tcU tFo tA0 sSB sSy sSz sET sEU sEV sSA
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tXA:kRZ bs7 2:=
 ⟨_,_,_,_,_,_,tXC,btc,tXy,tXw⟩
theorem tXz:kRX.kR3 bs7 btb fJB fJs 2535078540881347857=true :=Kq
theorem tXx:kRB bs7 btb 1 (kRX.score fJs fJB):=
 kRB.build tfM tfN tfO tfP tfQ tfR tFU tBw sUF sUC sUD sGr sGs sGt sUE
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Kq
theorem tXB:kRZ bs7 1:=
 ⟨_,_,_,_,_,_,tXC,btc,tXz,tXx⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeA39x20:bpB:=⟨0⟩
theorem tXG:kR0 btj btn:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tXE:kRX.kR3 btj btn fJJ fJC 2524723288756017466=true:=by decide+kernel
theorem tXD:kRB btj btn 0 (kRX.score fJC fJJ):=
 kRB.build ti8 ti9 tja tjb tjc tjd tGs tB4 sWR sWO sWP sH5 sH6 sH7 sWQ
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tXF:kRZ btj 0:=
 ⟨_,_,_,_,_,_,tXG,bto,tXE,tXD⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB0x20:bpB:=⟨1⟩
theorem tYc:kR0 bp0 bvf:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYa:kRX.kR3 bp0 bvf fJ8 fJ5 2529589138950991897=true:=by decide+kernel
theorem tX9:kRB bp0 bvf 0 (kRX.score fJ5 fJ8):=
 kRB.build tkG tkH tkI tkJ tkK tkL tGI tCk sXT sXQ sXR sIR sIS sIT sXS
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYb:kRZ bp0 0:=
 ⟨_,_,_,_,_,_,tYc,bvg,tYa,tX9⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB1x20:bpB:=⟨1⟩
theorem tYU:kR0 bp1 bwV:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYS:kRX.kR3 bp1 bwV fLx fLv 2543736790267357427=true:=by decide+kernel
theorem tYR:kRB bp1 bwV 0 (kRX.score fLv fLx):=
 kRB.build tmO tmP tmQ tmR tmS tmT tG4 tCG sZj sZg sZh sJV sJW sJX sZi
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYT:kRZ bp1 0:=
 ⟨_,_,_,_,_,_,tYU,bwW,tYS,tYR⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB2x20:bpB:=⟨1⟩
theorem tZC:kR0 bp2 byk:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZA:kRX.kR3 bp2 byk fMx fMv 2548175446652740722=true:=by decide+kernel
theorem tZz:kRB bp2 byk 0 (kRX.score fMv fMx):=
 kRB.build tpb tpc tpd tpe tpf tpg tHq tC2 s0J s0G s0H sKZ sK0 sK1 s0I
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZB:kRZ bp2 0:=
 ⟨_,_,_,_,_,_,tZC,byl,tZA,tZz⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB3x20:bpB:=⟨1⟩
theorem t0k:kR0 bp3 bzg:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0i:kRX.kR3 bp3 bzg fNs fNq 2550357859920028626=true:=by decide+kernel
theorem t0h:kRB bp3 bzg 0 (kRX.score fNq fNs):=
 kRB.build trl trm trn tro trp trq tHM tDo s2n s2k s2l sL3 sL4 sL5 s2m
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0j:kRZ bp3 0:=
 ⟨_,_,_,_,_,_,t0k,bzh,t0i,t0h⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB4x20:bpB:=⟨1⟩
theorem t0o:kR0 bp4 bzn:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0m:kRX.kR3 bp4 bzn fNv fNt 2550208695419803016=true:=by decide+kernel
theorem t0l:kRB bp4 bzn 0 (kRX.score fNt fNv):=
 kRB.build trx trz trB trC trD trE tHO tDq s2v s2s s2t sL9 sMa sMb s2u
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0n:kRZ bp4 0:=
 ⟨_,_,_,_,_,_,t0o,bzo,t0m,t0l⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB5x20:bpB:=⟨1⟩
theorem t0t:kR0 bp5 bzs:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0q:kRX.kR3 bp5 bzs fNy fNw 2544747221123721265=true:=by decide+kernel
theorem t0p:kRB bp5 bzs 0 (kRX.score fNw fNy):=
 kRB.build trL trM trN trO trP trQ tHQ tDs s2D s2A s2B sMf sMg sMh s2C
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0r:kRZ bp5 0:=
 ⟨_,_,_,_,_,_,t0t,bzt,t0q,t0p⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB6x20:bpB:=⟨1⟩
theorem t0x:kR0 bp6 bzx:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0v:kRX.kR3 bp6 bzx fNB fNz 2549443579435141540=true:=by decide+kernel
theorem t0u:kRB bp6 bzx 0 (kRX.score fNz fNB):=
 kRB.build trZ tr0 tr1 tr2 tr3 tr4 tHS tDu s2L s2I s2J sMm sMn sMo s2K
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0w:kRZ bp6 0:=
 ⟨_,_,_,_,_,_,t0x,bzy,t0v,t0u⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB7x20:bpB:=⟨1⟩
theorem t0B:kR0 bp7 bzE:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0z:kRX.kR3 bp7 bzE fNE fNC 2548639397248626624=true:=by decide+kernel
theorem t0y:kRB bp7 bzE 0 (kRX.score fNC fNE):=
 kRB.build tsb tsc tsd tse tsf tsg tHU tDw s2T s2Q s2R sMs sMt sMu s2S
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0A:kRZ bp7 0:=
 ⟨_,_,_,_,_,_,t0B,bzF,t0z,t0y⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB8x20:bpB:=⟨1⟩
theorem t0F:kR0 bp8 bzJ:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0D:kRX.kR3 bp8 bzJ fNH fNF 2547022045358003400=true:=by decide+kernel
theorem t0C:kRB bp8 bzJ 0 (kRX.score fNF fNH):=
 kRB.build tsn tso tsp tsq tsr tss tHW tDy s3b s2Y s2Z sMy sMz sMA s3a
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0E:kRZ bp8 0:=
 ⟨_,_,_,_,_,_,t0F,bzK,t0D,t0C⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB9x20:bpB:=⟨1⟩
theorem t0J:kR0 bp9 bzQ:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0H:kRX.kR3 bp9 bzQ fNK fNI 2549453595364551888=true:=by decide+kernel
theorem t0G:kRB bp9 bzQ 0 (kRX.score fNI fNK):=
 kRB.build tsz tsA tsB tsC tsD tsE tHY tDA s3j s3g s3h sME sMF sMG s3i
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0I:kRZ bp9 0:=
 ⟨_,_,_,_,_,_,t0J,bzR,t0H,t0G⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB10x20:bpB:=⟨1⟩
theorem tYg:kR0 bpJ bvm:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYe:kRX.kR3 bpJ bvm fKb fJ9 2547481974310465250=true:=by decide+kernel
theorem tYd:kRB bpJ bvm 0 (kRX.score fJ9 fKb):=
 kRB.build tkS tkT tkU tkV tkW tkX tGK tCm sX1 sXY sXZ sIX sIY sIZ sX0
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYf:kRZ bpJ 0:=
 ⟨_,_,_,_,_,_,tYg,bvn,tYe,tYd⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB11x20:bpB:=⟨1⟩
theorem tYk:kR0 bpP bvz:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYi:kRX.kR3 bpP bvz fKk fKc 2549100299796868844=true:=by decide+kernel
theorem tYh:kRB bpP bvz 0 (kRX.score fKc fKk):=
 kRB.build tk4 tk5 tk6 tk7 tk8 tk9 tGM tCo sX9 sX6 sX7 sI3 sI4 sI5 sX8
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYj:kRZ bpP 0:=
 ⟨_,_,_,_,_,_,tYk,bvA,tYi,tYh⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB12x20:bpB:=⟨1⟩
theorem tYo:kR0 bpV bvM:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYm:kRX.kR3 bpV bvM fKt fKl 2547041716661372518=true:=by decide+kernel
theorem tYl:kRB bpV bvM 0 (kRX.score fKl fKt):=
 kRB.build tlg tlh tli tlj tlk tll tGO tCq sYh sYe sYf sI9 sJa sJb sYg
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYn:kRZ bpV 0:=
 ⟨_,_,_,_,_,_,tYo,bvN,tYm,tYl⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB13x20:bpB:=⟨1⟩
theorem tYs:kR0 bqb bvV:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYq:kRX.kR3 bqb bvV fKC fKu 2549084820367761033=true:=by decide+kernel
theorem tYp:kRB bqb bvV 0 (kRX.score fKu fKC):=
 kRB.build tls tlt tlu tlv tlw tlx tGQ tCs sYp sYm sYn sJf sJg sJh sYo
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYr:kRZ bqb 0:=
 ⟨_,_,_,_,_,_,tYs,bvW,tYq,tYp⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB14x20:bpB:=⟨1⟩
theorem tYw:kR0 bqh bv3:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYu:kRX.kR3 bqh bv3 fKL fKD 2548746200163307876=true:=by decide+kernel
theorem tYt:kRB bqh bv3 0 (kRX.score fKD fKL):=
 kRB.build tlE tlF tlG tlH tlI tlJ tGS tCu sYx sYu sYv sJl sJm sJn sYw
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYv:kRZ bqh 0:=
 ⟨_,_,_,_,_,_,tYw,bv4,tYu,tYt⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB15x20:bpB:=⟨1⟩
theorem tYA:kR0 bqn bwc:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYy:kRX.kR3 bqn bwc fKU fKM 2548551545296466588=true:=by decide+kernel
theorem tYx:kRB bqn bwc 0 (kRX.score fKM fKU):=
 kRB.build tlQ tlR tlS tlT tlU tlV tGU tCw sYF sYC sYD sJr sJs sJt sYE
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYz:kRZ bqn 0:=
 ⟨_,_,_,_,_,_,tYA,bwe,tYy,tYx⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB16x20:bpB:=⟨1⟩
theorem tYE:kR0 bqt bwk:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYC:kRX.kR3 bqt bwk fK3 fKV 2547666816764957172=true:=by decide+kernel
theorem tYB:kRB bqt bwk 0 (kRX.score fKV fK3):=
 kRB.build tl2 tl3 tl4 tl5 tl6 tl7 tGW tCy sYN sYK sYL sJx sJy sJz sYM
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYD:kRZ bqt 0:=
 ⟨_,_,_,_,_,_,tYE,bwl,tYC,tYB⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB17x20:bpB:=⟨1⟩
theorem tYI:kR0 bqz bwx:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYG:kRX.kR3 bqz bwx fLc fK4 2547001533143367700=true:=by decide+kernel
theorem tYF:kRB bqz bwx 0 (kRX.score fK4 fLc):=
 kRB.build tme tmf tmg tmh tmi tmj tGY tCA sYV sYS sYT sJD sJE sJF sYU
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYH:kRZ bqz 0:=
 ⟨_,_,_,_,_,_,tYI,bwy,tYG,tYF⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB18x20:bpB:=⟨1⟩
theorem tYM:kR0 bqF bwI:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYK:kRX.kR3 bqF bwI fLl fLd 2549287949175166306=true:=by decide+kernel
theorem tYJ:kRB bqF bwI 0 (kRX.score fLd fLl):=
 kRB.build tmq tmr tms tmt tmu tmv tG0 tCC sY3 sY0 sY1 sJJ sJK sJL sY2
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYL:kRZ bqF 0:=
 ⟨_,_,_,_,_,_,tYM,bwJ,tYK,tYJ⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB19x20:bpB:=⟨1⟩
theorem tYQ:kR0 bqL bwR:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYO:kRX.kR3 bqL bwR fLu fLm 2535498978880594625=true:=by decide+kernel
theorem tYN:kRB bqL bwR 0 (kRX.score fLm fLu):=
 kRB.build tmC tmD tmE tmF tmG tmH tG2 tCE sZb sY8 sY9 sJP sJQ sJR sZa
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYP:kRZ bqL 0:=
 ⟨_,_,_,_,_,_,tYQ,bwS,tYO,tYN⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB20x20:bpB:=⟨1⟩
theorem tYY:kR0 bqW bw1:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tYW:kRX.kR3 bqW bw1 fLA fLy 2549964779532013287=true:=by decide+kernel
theorem tYV:kRB bqW bw1 0 (kRX.score fLy fLA):=
 kRB.build tm0 tm1 tm2 tm3 tm4 tm5 tG6 tCI sZr sZo sZp sJ1 sJ2 sJ3 sZq
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tYX:kRZ bqW 0:=
 ⟨_,_,_,_,_,_,tYY,bw2,tYW,tYV⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB21x20:bpB:=⟨1⟩
theorem tY2:kR0 bq2 bw8:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tY0:kRX.kR3 bq2 bw8 fLJ fLB 2541739305020472396=true:=by decide+kernel
theorem tYZ:kRB bq2 bw8 0 (kRX.score fLB fLJ):=
 kRB.build tnc tnd tne tnf tng tnh tG8 tCK sZz sZw sZx sJ7 sJ8 sJ9 sZy
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tY1:kRZ bq2 0:=
 ⟨_,_,_,_,_,_,tY2,bw9,tY0,tYZ⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB22x20:bpB:=⟨1⟩
theorem tY6:kR0 bq8 bxh:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tY4:kRX.kR3 bq8 bxh fLS fLK 2552106779638769018=true:=by decide+kernel
theorem tY3:kRB bq8 bxh 0 (kRX.score fLK fLS):=
 kRB.build tno tnp tnq tnr tns tnt tHa tCM sZH sZE sZF sKd sKe sKf sZG
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tY5:kRZ bq8 0:=
 ⟨_,_,_,_,_,_,tY6,bxi,tY4,tY3⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB23x20:bpB:=⟨1⟩
theorem tZa:kR0 bxz bxD:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tY8:kRX.kR3 bxz bxD fL0 fLT 2547469331605163750=true:=by decide+kernel
theorem tY7:kRB bxz bxD 0 (kRX.score fLT fL0):=
 kRB.build tnA tnB tnC tnD tnE tnF tHc tCO sZP sZM sZN sKj sKk sKl sZO
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tY9:kRZ bxz 0:=
 ⟨_,_,_,_,_,_,tZa,bxE,tY8,tY7⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB24x20:bpB:=⟨1⟩
theorem tZe:kR0 brf bxH:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZc:kRX.kR3 brf bxH fL3 fL1 2539936459851092924=true:=by decide+kernel
theorem tZb:kRB brf bxH 0 (kRX.score fL1 fL3):=
 kRB.build tnM tnN tnO tnP tnQ tnR tHe tCQ sZX sZU sZV sKp sKq sKr sZW
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZd:kRZ brf 0:=
 ⟨_,_,_,_,_,_,tZe,bxI,tZc,tZb⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB25x20:bpB:=⟨1⟩
theorem tZi:kR0 brl bxO:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZg:kRX.kR3 brl bxO fL6 fL4 2545311695834391816=true:=by decide+kernel
theorem tZf:kRB brl bxO 0 (kRX.score fL4 fL6):=
 kRB.build tnY tnZ tn0 tn1 tn2 tn3 tHg tCS sZ5 sZ2 sZ3 sKv sKw sKx sZ4
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZh:kRZ brl 0:=
 ⟨_,_,_,_,_,_,tZi,bxP,tZg,tZf⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB26x20:bpB:=⟨1⟩
theorem tZm:kR0 brr bxY:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZk:kRX.kR3 brr bxY fMf fL7 2540282431221933099=true:=by decide+kernel
theorem tZj:kRB brr bxY 0 (kRX.score fL7 fMf):=
 kRB.build toa tob toc tod toe tof tHi tCU s0d s0a s0b sKB sKC sKD s0c
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZl:kRZ brr 0:=
 ⟨_,_,_,_,_,_,tZm,bxZ,tZk,tZj⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB27x20:bpB:=⟨1⟩
theorem tZq:kR0 brx bx7:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZo:kRX.kR3 brx bx7 fMo fMg 2550208921327312213=true:=by decide+kernel
theorem tZn:kRB brx bx7 0 (kRX.score fMg fMo):=
 kRB.build ton too toq tos tou tov tHk tCW s0l s0i s0j sKH sKI sKJ s0k
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZp:kRZ brx 0:=
 ⟨_,_,_,_,_,_,tZq,bx8,tZo,tZn⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB28x20:bpB:=⟨1⟩
theorem tZu:kR0 brD byc:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZs:kRX.kR3 brD byc fMr fMp 2538076391512022483=true:=by decide+kernel
theorem tZr:kRB brD byc 0 (kRX.score fMp fMr):=
 kRB.build toF toG toH toI toJ toM tHm tCY s0t s0q s0r sKN sKO sKP s0s
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZt:kRZ brD 0:=
 ⟨_,_,_,_,_,_,tZu,byd,tZs,tZr⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB29x20:bpB:=⟨1⟩
theorem tZy:kR0 brJ byg:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZw:kRX.kR3 brJ byg fMu fMs 2548474309474040682=true:=by decide+kernel
theorem tZv:kRB brJ byg 0 (kRX.score fMs fMu):=
 kRB.build toY to0 to1 to2 to3 to4 tHo tC0 s0B s0y s0z sKT sKU sKV s0A
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZx:kRZ brJ 0:=
 ⟨_,_,_,_,_,_,tZy,byh,tZw,tZv⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB30x20:bpB:=⟨1⟩
theorem tZG:kR0 brV byt:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZE:kRX.kR3 brV byt fMG fMy 2555760780064125458=true:=by decide+kernel
theorem tZD:kRB brV byt 0 (kRX.score fMy fMG):=
 kRB.build tpn tpo tpp tpq tpr tps tHs tC4 s0R s0O s0P sK5 sK6 sK7 s0Q
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZF:kRZ brV 0:=
 ⟨_,_,_,_,_,_,tZG,byu,tZE,tZD⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB31x20:bpB:=⟨1⟩
theorem tZK:kR0 br2 byz:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZI:kRX.kR3 br2 byz fMP fMH 2551839983695545310=true:=by decide+kernel
theorem tZH:kRB br2 byz 0 (kRX.score fMH fMP):=
 kRB.build tpz tpA tpB tpC tpD tpE tHu tC6 s0Z s0W s0X sLb sLc sLd s0Y
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZJ:kRZ br2 0:=
 ⟨_,_,_,_,_,_,tZK,byA,tZI,tZH⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB32x20:bpB:=⟨1⟩
theorem tZO:kR0 br9 byF:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZM:kRX.kR3 br9 byF fMY fMQ 2545179559292448498=true:=by decide+kernel
theorem tZL:kRB br9 byF 0 (kRX.score fMQ fMY):=
 kRB.build tpL tpM tpN tpO tpP tpQ tHw tC8 s1b s08 s09 sLh sLi sLj s1a
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZN:kRZ br9 0:=
 ⟨_,_,_,_,_,_,tZO,byG,tZM,tZL⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB33x20:bpB:=⟨1⟩
theorem tZS:kR0 bsf byJ:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZQ:kRX.kR3 bsf byJ fM7 fMZ 2548561849712679441=true:=by decide+kernel
theorem tZP:kRB bsf byJ 0 (kRX.score fMZ fM7):=
 kRB.build tpX tpY tpZ tp0 tp1 tp2 tHy tDa s1j s1g s1h sLn sLo sLp s1i
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZR:kRZ bsf 0:=
 ⟨_,_,_,_,_,_,tZS,byK,tZQ,tZP⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB34x20:bpB:=⟨1⟩
theorem tZW:kR0 bsq byP:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZU:kRX.kR3 bsq byP fNa fM8 2535434895907182136=true:=by decide+kernel
theorem tZT:kRB bsq byP 0 (kRX.score fM8 fNa):=
 kRB.build tp9 tqa tqb tqc tqd tqe tHA tDc s1r s1o s1p sLt sLu sLv s1q
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZV:kRZ bsq 0:=
 ⟨_,_,_,_,_,_,tZW,byQ,tZU,tZT⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB35x20:bpB:=⟨1⟩
theorem tZ0:kR0 bsE byT:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZY:kRX.kR3 bsE byT fNd fNb 2535982067130313257=true:=by decide+kernel
theorem tZX:kRB bsE byT 0 (kRX.score fNb fNd):=
 kRB.build tql tqm tqn tqo tqp tqq tHC tDe s1z s1w s1x sLz sLA sLB s1y
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZZ:kRZ bsE 0:=
 ⟨_,_,_,_,_,_,tZ0,byU,tZY,tZX⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB36x20:bpB:=⟨1⟩
theorem tZ4:kR0 bsL byZ:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZ2:kRX.kR3 bsL byZ fNg fNe 2539346495572964789=true:=by decide+kernel
theorem tZ1:kRB bsL byZ 0 (kRX.score fNe fNg):=
 kRB.build tqx tqy tqz tqA tqB tqC tHE tDg s1H s1E s1F sLF sLG sLH s1G
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZ3:kRZ bsL 0:=
 ⟨_,_,_,_,_,_,tZ4,by0,tZ2,tZ1⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB37x20:bpB:=⟨1⟩
theorem tZ8:kR0 bsW by3:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem tZ6:kRX.kR3 bsW by3 fNj fNh 2533536239346081798=true:=by decide+kernel
theorem tZ5:kRB bsW by3 0 (kRX.score fNh fNj):=
 kRB.build tqJ tqK tqL tqM tqN tqO tHG tDi s1P s1M s1N sLL sLM sLN s1O
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem tZ7:kRZ bsW 0:=
 ⟨_,_,_,_,_,_,tZ8,by4,tZ6,tZ5⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB38x20:bpB:=⟨1⟩
theorem t0c:kR0 bs7 by7:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0a:kRX.kR3 bs7 by7 fNm fNk 2535011788577858630=true:=by decide+kernel
theorem tZ9:kRB bs7 by7 0 (kRX.score fNk fNm):=
 kRB.build tqV tqW tqX tqY tqZ tq0 tHI tDk s1X s1U s1V sLR sLS sLT s1W
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0b:kRZ bs7 0:=
 ⟨_,_,_,_,_,_,t0c,by8,t0a,tZ9⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeB39x20:bpB:=⟨1⟩
theorem t0g:kR0 btj bzc:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0e:kRX.kR3 btj bzc fNp fNn 2532806659323443991=true:=by decide+kernel
theorem t0d:kRB btj bzc 0 (kRX.score fNn fNp):=
 kRB.build tq7 tq8 tq9 tra trb trd tHK tDm s2f s2c s2d sLX sLY sLZ s2e
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0f:kRZ btj 0:=
 ⟨_,_,_,_,_,_,t0g,bzd,t0e,t0d⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC0x20:bpB:=⟨2⟩
theorem t0N:kR0 bp0 bzU:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0L:kRX.kR3 bp0 bzU fNN fNL 2532686942218813604=true:=by decide+kernel
theorem t0K:kRB bp0 bzU 0 (kRX.score fNL fNN):=
 kRB.build tsL tsM tsN tsO tsP tsQ tH0 tDC s3r s3o s3p sMK sML sMM s3q
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0M:kRZ bp0 0:=
 ⟨_,_,_,_,_,_,t0N,bzV,t0L,t0K⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC1x20:bpB:=⟨2⟩
theorem t1v:kR0 bp1 bAF:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1t:kRX.kR3 bp1 bAF fOl fOj 2524738072213990967=true:=by decide+kernel
theorem t1s:kRB bp1 bAF 0 (kRX.score fOj fOl):=
 kRB.build tuT tuU tuV tuW tuX tuY tIm tDY s5b s4Y s4Z sNO sNP sNQ s5a
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1u:kRZ bp1 0:=
 ⟨_,_,_,_,_,_,t1v,bAG,t1t,t1s⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC2x20:bpB:=⟨2⟩
theorem t2n:kR0 bp2 bBr:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2l:kRX.kR3 bp2 bBr fOS fOQ 2542298823015705002=true:=by decide+kernel
theorem t2k:kRB bp2 bBr 0 (kRX.score fOQ fOS):=
 kRB.build tw2 tw3 tw4 tw5 tw6 tw7 tII tEk s6L s6I s6J sOS sOT sOU s6K
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2m:kRZ bp2 0:=
 ⟨_,_,_,_,_,_,t2n,bBs,t2l,t2k⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC3x20:bpB:=⟨2⟩
theorem t3g:kR0 bp3 bB9:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3e:kRX.kR3 bp3 bB9 fPp fPn 2542109142035938386=true:=by decide+kernel
theorem t3d:kRB bp3 bB9 0 (kRX.score fPn fPp):=
 kRB.build tza tzb tzc tzd tze tzf tI4 tEG s8v s8s s8t sPW sPX sPY s8u
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3f:kRZ bp3 0:=
 ⟨_,_,_,_,_,_,t3g,bCa,t3e,t3d⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC4x20:bpB:=⟨2⟩
theorem t3k:kR0 bp4 bCd:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3i:kRX.kR3 bp4 bCd fPs fPq 2529049543262968168=true:=by decide+kernel
theorem t3h:kRB bp4 bCd 0 (kRX.score fPq fPs):=
 kRB.build tzm tzn tzo tzp tzq tzr tI6 tEI s8D s8A s8B sP2 sP3 sP4 s8C
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3j:kRZ bp4 0:=
 ⟨_,_,_,_,_,_,t3k,bCe,t3i,t3h⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC5x20:bpB:=⟨2⟩
theorem t3o:kR0 bp5 bCh:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3m:kRX.kR3 bp5 bCh fPv fPt 2535982562348013146=true:=by decide+kernel
theorem t3l:kRB bp5 bCh 0 (kRX.score fPt fPv):=
 kRB.build tzy tzz tzA tzB tzC tzD tI8 tEK s8L s8I s8J sP8 sP9 sQa s8K
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3n:kRZ bp5 0:=
 ⟨_,_,_,_,_,_,t3o,bCi,t3m,t3l⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC6x20:bpB:=⟨2⟩
theorem t3s:kR0 bp6 bCl:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3q:kRX.kR3 bp6 bCl fPy fPw 2497095542849633782=true:=by decide+kernel
theorem t3p:kRB bp6 bCl 0 (kRX.score fPw fPy):=
 kRB.build tzK tzL tzM tzN tzO tzP tJa tEM s8T s8Q s8R sQe sQf sQg s8S
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3r:kRZ bp6 0:=
 ⟨_,_,_,_,_,_,t3s,bCm,t3q,t3p⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC7x20:bpB:=⟨2⟩
theorem t3w:kR0 bp7 bCp:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3u:kRX.kR3 bp7 bCp fPB fPz 2536314374767139412=true:=by decide+kernel
theorem t3t:kRB bp7 bCp 0 (kRX.score fPz fPB):=
 kRB.build tzW tzX tzY tzZ tz0 tz1 tJc tEO s9b s8Y s8Z sQk sQl sQm s9a
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3v:kRZ bp7 0:=
 ⟨_,_,_,_,_,_,t3w,bCq,t3u,t3t⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC8x20:bpB:=⟨2⟩
theorem t3A:kR0 bp8 bCt:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3y:kRX.kR3 bp8 bCt fPE fPC 2543690361786047797=true:=by decide+kernel
theorem t3x:kRB bp8 bCt 0 (kRX.score fPC fPE):=
 kRB.build tz8 tz9 tAa tAb tAc tAd tJe tEQ s9j s9g s9h sQq sQr sQs s9i
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3z:kRZ bp8 0:=
 ⟨_,_,_,_,_,_,t3A,bCu,t3y,t3x⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC9x20:bpB:=⟨2⟩
theorem t3E:kR0 bp9 bCx:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3C:kRX.kR3 bp9 bCx fPH fPF 2544140986649090280=true:=by decide+kernel
theorem t3B:kRB bp9 bCx 0 (kRX.score fPF fPH):=
 kRB.build tAk tAl tAm tAn tAo tAp tJg tES s9r s9o s9p sQw sQx sQy s9q
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3D:kRZ bp9 0:=
 ⟨_,_,_,_,_,_,t3E,bCy,t3C,t3B⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC10x20:bpB:=⟨2⟩
theorem t0R:kR0 bpJ bzY:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0P:kRX.kR3 bpJ bzY fNQ fNO 2552763292697851667=true:=by decide+kernel
theorem t0O:kRB bpJ bzY 0 (kRX.score fNO fNQ):=
 kRB.build tsX tsY tsZ ts0 ts1 ts2 tH2 tDE s3z s3w s3x sMQ sMR sMS s3y
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0Q:kRZ bpJ 0:=
 ⟨_,_,_,_,_,_,t0R,bzZ,t0P,t0O⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC11x20:bpB:=⟨2⟩
theorem t0V:kR0 bpP bz3:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0T:kRX.kR3 bpP bz3 fNT fNR 2554435247533456800=true:=by decide+kernel
theorem t0S:kRB bpP bz3 0 (kRX.score fNR fNT):=
 kRB.build ts9 tta ttb ttc ttd tte tH4 tDG s3H s3E s3F sMW sMX sMY s3G
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0U:kRZ bpP 0:=
 ⟨_,_,_,_,_,_,t0V,bz4,t0T,t0S⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC12x20:bpB:=⟨2⟩
theorem t0Z:kR0 bpV bz8:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t0X:kRX.kR3 bpV bz8 fNW fNU 2524790314060005660=true:=by decide+kernel
theorem t0W:kRB bpV bz8 0 (kRX.score fNU fNW):=
 kRB.build ttl ttm ttn tto ttp ttq tH6 tDI s3P s3M s3N sM2 sM3 sM4 s3O
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t0Y:kRZ bpV 0:=
 ⟨_,_,_,_,_,_,t0Z,bz9,t0X,t0W⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC13x20:bpB:=⟨2⟩
theorem t03:kR0 bqb bAc:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t01:kRX.kR3 bqb bAc fNZ fNX 2528554307384997794=true:=by decide+kernel
theorem t00:kRB bqb bAc 0 (kRX.score fNX fNZ):=
 kRB.build ttx tty ttz ttA ttB ttC tH8 tDK s3X s3U s3V sM8 sM9 sNa s3W
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t02:kRZ bqb 0:=
 ⟨_,_,_,_,_,_,t03,bAd,t01,t00⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC14x20:bpB:=⟨2⟩
theorem t07:kR0 bqh bAg:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t05:kRX.kR3 bqh bAg fN2 fN0 2539074965387233082=true:=by decide+kernel
theorem t04:kRB bqh bAg 0 (kRX.score fN0 fN2):=
 kRB.build ttJ ttK ttL ttM ttN ttO tIa tDM s4f s4c s4d sNe sNf sNg s4e
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t06:kRZ bqh 0:=
 ⟨_,_,_,_,_,_,t07,bAh,t05,t04⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC15x20:bpB:=⟨2⟩
theorem t1b:kR0 bqn bAk:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t09:kRX.kR3 bqn bAk fN5 fN3 2555701756791511292=true:=by decide+kernel
theorem t08:kRB bqn bAk 0 (kRX.score fN3 fN5):=
 kRB.build ttV ttW ttX ttY ttZ tt0 tIc tDO s4n s4k s4l sNk sNl sNm s4m
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1a:kRZ bqn 0:=
 ⟨_,_,_,_,_,_,t1b,bAl,t09,t08⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC16x20:bpB:=⟨2⟩
theorem t1f:kR0 bqt bAo:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1d:kRX.kR3 bqt bAo fN8 fN6 2564464435650502838=true:=by decide+kernel
theorem t1c:kRB bqt bAo 0 (kRX.score fN6 fN8):=
 kRB.build tt7 tt8 tt9 tua tub tuc tIe tDQ s4v s4s s4t sNq sNr sNs s4u
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1e:kRZ bqt 0:=
 ⟨_,_,_,_,_,_,t1f,bAp,t1d,t1c⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC17x20:bpB:=⟨2⟩
theorem t1j:kR0 bqz bAs:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1h:kRX.kR3 bqz bAs fOb fN9 2546880733894471820=true:=by decide+kernel
theorem t1g:kRB bqz bAs 0 (kRX.score fN9 fOb):=
 kRB.build tuj tuk tul tum tun tuo tIg tDS s4D s4A s4B sNw sNx sNy s4C
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1i:kRZ bqz 0:=
 ⟨_,_,_,_,_,_,t1j,bAt,t1h,t1g⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC18x20:bpB:=⟨2⟩
theorem t1n:kR0 bqF bAx:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1l:kRX.kR3 bqF bAx fOe fOc 2545635595275619236=true:=by decide+kernel
theorem t1k:kRB bqF bAx 0 (kRX.score fOc fOe):=
 kRB.build tuv tuw tux tuy tuz tuA tIi tDU s4L s4I s4J sNC sND sNE s4K
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1m:kRZ bqF 0:=
 ⟨_,_,_,_,_,_,t1n,bAy,t1l,t1k⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC19x20:bpB:=⟨2⟩
theorem t1r:kR0 bqL bAB:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1p:kRX.kR3 bqL bAB fOi fOg 2546889337279150719=true:=by decide+kernel
theorem t1o:kRB bqL bAB 0 (kRX.score fOg fOi):=
 kRB.build tuH tuI tuJ tuK tuL tuM tIk tDW s4T s4Q s4R sNI sNJ sNK s4S
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1q:kRZ bqL 0:=
 ⟨_,_,_,_,_,_,t1r,bAC,t1p,t1o⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC20x20:bpB:=⟨2⟩
theorem t1z:kR0 bqW bAK:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1x:kRX.kR3 bqW bAK fOo fOm 2562399758081978398=true:=by decide+kernel
theorem t1w:kRB bqW bAK 0 (kRX.score fOm fOo):=
 kRB.build tu5 tu6 tu7 tu8 tu9 tva tIo tD0 s5j s5g s5h sNU sNV sNW s5i
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1y:kRZ bqW 0:=
 ⟨_,_,_,_,_,_,t1z,bAL,t1x,t1w⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC21x20:bpB:=⟨2⟩
theorem t1D:kR0 bq2 bAO:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1B:kRX.kR3 bq2 bAO fOr fOp 2545646530335574486=true:=by decide+kernel
theorem t1A:kRB bq2 bAO 0 (kRX.score fOp fOr):=
 kRB.build tvh tvi tvj tvk tvl tvm tIq tD2 s5r s5o s5p sN0 sN1 sN2 s5q
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1C:kRZ bq2 0:=
 ⟨_,_,_,_,_,_,t1D,bAP,t1B,t1A⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC22x20:bpB:=⟨2⟩
theorem t1H:kR0 bq8 bAS:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1F:kRX.kR3 bq8 bAS fOu fOs 2561065518474556047=true:=by decide+kernel
theorem t1E:kRB bq8 bAS 0 (kRX.score fOs fOu):=
 kRB.build tvt tvu tvv tvw tvx tvy tIs tD4 s5z s5w s5x sN6 sN7 sN8 s5y
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1G:kRZ bq8 0:=
 ⟨_,_,_,_,_,_,t1H,bAT,t1F,t1E⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC23x20:bpB:=⟨2⟩
theorem t1L:kR0 bxz bAX:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1J:kRX.kR3 bxz bAX fOx fOv 2549410876494023516=true:=by decide+kernel
theorem t1I:kRB bxz bAX 0 (kRX.score fOv fOx):=
 kRB.build tvF tvG tvH tvI tvJ tvK tIu tD6 s5H s5E s5F sOc sOd sOe s5G
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1K:kRZ bxz 0:=
 ⟨_,_,_,_,_,_,t1L,bAY,t1J,t1I⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC24x20:bpB:=⟨2⟩
theorem t1P:kR0 brf bA2:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1N:kRX.kR3 brf bA2 fOA fOy 2556494556736778947=true:=by decide+kernel
theorem t1M:kRB brf bA2 0 (kRX.score fOy fOA):=
 kRB.build tvR tvS tvT tvU tvV tvW tIw tD8 s5P s5M s5N sOi sOj sOk s5O
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1O:kRZ brf 0:=
 ⟨_,_,_,_,_,_,t1P,bA3,t1N,t1M⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC25x20:bpB:=⟨2⟩
theorem t1T:kR0 brl bA7:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1R:kRX.kR3 brl bA7 fOD fOB 2544511163588362376=true:=by decide+kernel
theorem t1Q:kRB brl bA7 0 (kRX.score fOB fOD):=
 kRB.build tv3 tv4 tv5 tv6 tv7 tv8 tIy tEa s5X s5U s5V sOo sOp sOq s5W
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1S:kRZ brl 0:=
 ⟨_,_,_,_,_,_,t1T,bA8,t1R,t1Q⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC26x20:bpB:=⟨2⟩
theorem t1X:kR0 brr bBb:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1V:kRX.kR3 brr bBb fOG fOE 2556451388358808964=true:=by decide+kernel
theorem t1U:kRB brr bBb 0 (kRX.score fOE fOG):=
 kRB.build twf twg twh twi twj twk tIA tEc s6f s6c s6d sOu sOv sOw s6e
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t1W:kRZ brr 0:=
 ⟨_,_,_,_,_,_,t1X,bBc,t1V,t1U⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC27x20:bpB:=⟨2⟩
theorem t2b:kR0 brx bBf:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t1Z:kRX.kR3 brx bBf fOJ fOH 2561099266272429052=true:=by decide+kernel
theorem t1Y:kRB brx bBf 0 (kRX.score fOH fOJ):=
 kRB.build tws twt twu twv tww twx tIC tEe s6n s6k s6l sOA sOB sOC s6m
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2a:kRZ brx 0:=
 ⟨_,_,_,_,_,_,t2b,bBg,t1Z,t1Y⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC28x20:bpB:=⟨2⟩
theorem t2f:kR0 brD bBj:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2d:kRX.kR3 brD bBj fOM fOK 2540277919149009978=true:=by decide+kernel
theorem t2c:kRB brD bBj 0 (kRX.score fOK fOM):=
 kRB.build twE twF twG twH twI twJ tIE tEg s6v s6s s6t sOG sOH sOI s6u
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2e:kRZ brD 0:=
 ⟨_,_,_,_,_,_,t2f,bBk,t2d,t2c⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC29x20:bpB:=⟨2⟩
theorem t2j:kR0 brJ bBn:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2h:kRX.kR3 brJ bBn fOP fON 2556339878157468795=true:=by decide+kernel
theorem t2g:kRB brJ bBn 0 (kRX.score fON fOP):=
 kRB.build twQ twR twS twT twU twV tIG tEi s6D s6A s6B sOM sON sOO s6C
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2i:kRZ brJ 0:=
 ⟨_,_,_,_,_,_,t2j,bBo,t2h,t2g⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC30x20:bpB:=⟨2⟩
theorem t2r:kR0 brV bBv:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2p:kRX.kR3 brV bBv fOV fOT 2559044041787131467=true:=by decide+kernel
theorem t2o:kRB brV bBv 0 (kRX.score fOT fOV):=
 kRB.build txe txf txg txh txi txj tIK tEm s6T s6Q s6R sOY sOZ sO0 s6S
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2q:kRZ brV 0:=
 ⟨_,_,_,_,_,_,t2r,bBw,t2p,t2o⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC31x20:bpB:=⟨2⟩
theorem t2w:kR0 br2 bBz:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2t:kRX.kR3 br2 bBz fOY fOW 2557125481148358586=true:=by decide+kernel
theorem t2s:kRB br2 bBz 0 (kRX.score fOW fOY):=
 kRB.build txq txr txs txt txu txv tIM tEo s7b s6Y s6Z sO4 sO5 sO6 s7a
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2u:kRZ br2 0:=
 ⟨_,_,_,_,_,_,t2w,bBA,t2t,t2s⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC32x20:bpB:=⟨2⟩
theorem t2A:kR0 br9 bBD:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2y:kRX.kR3 br9 bBD fO1 fOZ 2553444673246256247=true:=by decide+kernel
theorem t2x:kRB br9 bBD 0 (kRX.score fOZ fO1):=
 kRB.build txC txD txE txF txG txH tIO tEq s7j s7g s7h sPa sPb sPc s7i
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2z:kRZ br9 0:=
 ⟨_,_,_,_,_,_,t2A,bBE,t2y,t2x⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC33x20:bpB:=⟨2⟩
theorem t2E:kR0 bsf bBH:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2C:kRX.kR3 bsf bBH fO4 fO2 2543101702559684098=true:=by decide+kernel
theorem t2B:kRB bsf bBH 0 (kRX.score fO2 fO4):=
 kRB.build txO txP txQ txR txS txT tIQ tEs s7r s7o s7p sPg sPh sPi s7q
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2D:kRZ bsf 0:=
 ⟨_,_,_,_,_,_,t2E,bBI,t2C,t2B⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC34x20:bpB:=⟨2⟩
theorem t2I:kR0 bsq bBL:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2G:kRX.kR3 bsq bBL fO7 fO5 2528535483525510436=true:=by decide+kernel
theorem t2F:kRB bsq bBL 0 (kRX.score fO5 fO7):=
 kRB.build tx0 tx1 tx2 tx3 tx4 tx5 tIS tEu s7z s7w s7x sPm sPn sPo s7y
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2H:kRZ bsq 0:=
 ⟨_,_,_,_,_,_,t2I,bBM,t2G,t2F⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC35x20:bpB:=⟨2⟩
theorem t2M:kR0 bsE bBP:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2K:kRX.kR3 bsE bBP fPa fO8 2534105340912338301=true:=by decide+kernel
theorem t2J:kRB bsE bBP 0 (kRX.score fO8 fPa):=
 kRB.build tyc tyd tye tyf tyg tyh tIU tEw s7H s7E s7F sPs sPt sPu s7G
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2L:kRZ bsE 0:=
 ⟨_,_,_,_,_,_,t2M,bBQ,t2K,t2J⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC36x20:bpB:=⟨2⟩
theorem t2Q:kR0 bsL bBT:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2O:kRX.kR3 bsL bBT fPd fPb 2535620307249715782=true:=by decide+kernel
theorem t2N:kRB bsL bBT 0 (kRX.score fPb fPd):=
 kRB.build tyo typ tyq tyr tys tyt tIW tEy s7P s7M s7N sPy sPz sPA s7O
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2P:kRZ bsL 0:=
 ⟨_,_,_,_,_,_,t2Q,bBU,t2O,t2N⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC37x20:bpB:=⟨2⟩
theorem t2U:kR0 bsW bBX:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2S:kRX.kR3 bsW bBX fPg fPe 2527934896908866300=true:=by decide+kernel
theorem t2R:kRB bsW bBX 0 (kRX.score fPe fPg):=
 kRB.build tyA tyB tyC tyD tyE tyF tIY tEA s7X s7U s7V sPE sPF sPG s7W
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2T:kRZ bsW 0:=
 ⟨_,_,_,_,_,_,t2U,bBY,t2S,t2R⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC38x20:bpB:=⟨2⟩
theorem t2Y:kR0 bs7 bB1:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t2W:kRX.kR3 bs7 bB1 fPj fPh 2527837282871589596=true:=by decide+kernel
theorem t2V:kRB bs7 bB1 0 (kRX.score fPh fPj):=
 kRB.build tyM tyN tyO tyP tyQ tyR tI0 tEC s8f s8c s8d sPK sPL sPM s8e
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t2X:kRZ bs7 0:=
 ⟨_,_,_,_,_,_,t2Y,bB2,t2W,t2V⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearServeC39x20:bpB:=⟨2⟩
theorem t3c:kR0 btj bB5:=
 kR0.checked (by decide+kernel) (hFE.dF4 _ rfl rfl rfl rfl)
theorem t3a:kRX.kR3 btj bB5 fPm fPk 2513747433715463204=true:=by decide+kernel
theorem t2Z:kRB btj bB5 0 (kRX.score fPk fPm):=
 kRB.build tyY tyZ ty0 ty1 ty2 ty3 tI2 tEE s8n s8k s8l sPQ sPR sPS s8m
  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide+kernel)
theorem t3b:kRZ btj 0:=
 ⟨_,_,_,_,_,_,t3c,bB6,t3a,t2Z⟩
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearStreetAx20:bpB:=⟨0⟩
theorem uUm:kR1 bp0:=Or.inl tUW
theorem uUn:kR1 bp1:=Or.inl tVE
theorem uUy:kR1 bp2:=Or.inl tWD
theorem uUJ:kR1 bp3:=Or.inl tXJ
theorem uUU:kR1 bp4:=Or.inl tXN
theorem uUV:kR1 bp5:=Or.inl tXR
theorem uUW:kR1 bp6:=Or.inl tXV
theorem uUX:kR1 bp7:=Or.inl tXZ
theorem uUY:kR1 bp8:=Or.inl tX3
theorem uUZ:kR1 bp9:=Or.inl tX7
theorem uUo:kR1 bpJ:=Or.inl tU0
theorem uUp:kR1 bpP:=Or.inl tU4
theorem uUq:kR1 bpV:=Or.inl tU8
theorem uUr:kR1 bqb:=Or.inl tVc
theorem uUs:kR1 bqh:=Or.inl tVg
theorem uUt:kR1 bqn:=Or.inl tVk
theorem uUu:kR1 bqt:=Or.inl tVo
theorem uUv:kR1 bqz:=Or.inl tVs
theorem uUw:kR1 bqF:=Or.inl tVw
theorem uUx:kR1 bqL:=Or.inl tVA
theorem uUz:kR1 bqW:=Or.inr ⟨tVL,tVK⟩
theorem uUA:kR1 bq2:=Or.inl tVP
theorem uUB:kR1 bq8:=Or.inl tVT
theorem uUC:kR1 bxz:=Or.inr ⟨t3L,t3H⟩
theorem uUD:kR1 brf:=Or.inr ⟨tV0,tVZ⟩
theorem uUE:kR1 brl:=Or.inr ⟨tV7,tV6⟩
theorem uUF:kR1 brr:=Or.inr ⟨tWe,tWd⟩
theorem uUG:kR1 brx:=Or.inr ⟨tWl,tWk⟩
theorem uUH:kR1 brD:=Or.inr ⟨tWs,tWr⟩
theorem uUI:kR1 brJ:=Or.inr ⟨tWz,tWy⟩
theorem uUK:kR1 brV:=Or.inr ⟨tWK,tWJ⟩
theorem uUL:kR1 br2:=Or.inr ⟨tWR,tWQ⟩
theorem uUM:kR1 br9:=Or.inr ⟨tWY,tWX⟩
theorem uUN:kR1 bsf:=Or.inr ⟨tW5,tW4⟩
theorem uUO:kR1 bsq:=Or.inl tW9
theorem uUP:kR1 bsE:=Or.inr ⟨tXg,tXf⟩
theorem uUQ:kR1 bsL:=Or.inr ⟨tXn,tXm⟩
theorem uUR:kR1 bsW:=Or.inr ⟨tXu,tXt⟩
theorem uUS:kR1 bs7:=Or.inr ⟨tXB,tXA⟩
theorem uUT:kR1 btj:=Or.inl tXF
theorem uUl:kRK (bp0 :: kRQ):=
 kRK.cons uUm (
 kRK.cons uUn (
 kRK.cons uUy (
 kRK.cons uUJ (
 kRK.cons uUU (
 kRK.cons uUV (
 kRK.cons uUW (
 kRK.cons uUX (
 kRK.cons uUY (
 kRK.cons uUZ (
 kRK.cons uUo (
 kRK.cons uUp (
 kRK.cons uUq (
 kRK.cons uUr (
 kRK.cons uUs (
 kRK.cons uUt (
 kRK.cons uUu (
 kRK.cons uUv (
 kRK.cons uUw (
 kRK.cons uUx (
 kRK.cons uUz (
 kRK.cons uUA (
 kRK.cons uUB (
 kRK.cons uUC (
 kRK.cons uUD (
 kRK.cons uUE (
 kRK.cons uUF (
 kRK.cons uUG (
 kRK.cons uUH (
 kRK.cons uUI (
 kRK.cons uUK (
 kRK.cons uUL (
 kRK.cons uUM (
 kRK.cons uUN (
 kRK.cons uUO (
 kRK.cons uUP (
 kRK.cons uUQ (
 kRK.cons uUR (
 kRK.cons uUS (
 kRK.cons uUT (
  kRK.nil))))))))))))))))))))))))))))))))))))))))
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearStreetBx20:bpB:=⟨1⟩
theorem uU0:kR1 bp0:=Or.inl tYb
theorem uU1:kR1 bp1:=Or.inl tYT
theorem uVc:kR1 bp2:=Or.inl tZB
theorem uVn:kR1 bp3:=Or.inl t0j
theorem uVy:kR1 bp4:=Or.inl t0n
theorem uVz:kR1 bp5:=Or.inl t0r
theorem uVA:kR1 bp6:=Or.inl t0w
theorem uVB:kR1 bp7:=Or.inl t0A
theorem uVC:kR1 bp8:=Or.inl t0E
theorem uVD:kR1 bp9:=Or.inl t0I
theorem uU2:kR1 bpJ:=Or.inl tYf
theorem uU3:kR1 bpP:=Or.inl tYj
theorem uU4:kR1 bpV:=Or.inl tYn
theorem uU5:kR1 bqb:=Or.inl tYr
theorem uU6:kR1 bqh:=Or.inl tYv
theorem uU7:kR1 bqn:=Or.inl tYz
theorem uU8:kR1 bqt:=Or.inl tYD
theorem uU9:kR1 bqz:=Or.inl tYH
theorem uVa:kR1 bqF:=Or.inl tYL
theorem uVb:kR1 bqL:=Or.inl tYP
theorem uVd:kR1 bqW:=Or.inl tYX
theorem uVe:kR1 bq2:=Or.inl tY1
theorem uVf:kR1 bq8:=Or.inl tY5
theorem uVg:kR1 bxz:=Or.inl tY9
theorem uVh:kR1 brf:=Or.inl tZd
theorem uVi:kR1 brl:=Or.inl tZh
theorem uVj:kR1 brr:=Or.inl tZl
theorem uVk:kR1 brx:=Or.inl tZp
theorem uVl:kR1 brD:=Or.inl tZt
theorem uVm:kR1 brJ:=Or.inl tZx
theorem uVo:kR1 brV:=Or.inl tZF
theorem uVp:kR1 br2:=Or.inl tZJ
theorem uVq:kR1 br9:=Or.inl tZN
theorem uVr:kR1 bsf:=Or.inl tZR
theorem uVs:kR1 bsq:=Or.inl tZV
theorem uVt:kR1 bsE:=Or.inl tZZ
theorem uVu:kR1 bsL:=Or.inl tZ3
theorem uVv:kR1 bsW:=Or.inl tZ7
theorem uVw:kR1 bs7:=Or.inl t0b
theorem uVx:kR1 btj:=Or.inl t0f
theorem bkd:kRK (bp0 :: kRQ):=
 kRK.cons uU0 (
 kRK.cons uU1 (
 kRK.cons uVc (
 kRK.cons uVn (
 kRK.cons uVy (
 kRK.cons uVz (
 kRK.cons uVA (
 kRK.cons uVB (
 kRK.cons uVC (
 kRK.cons uVD (
 kRK.cons uU2 (
 kRK.cons uU3 (
 kRK.cons uU4 (
 kRK.cons uU5 (
 kRK.cons uU6 (
 kRK.cons uU7 (
 kRK.cons uU8 (
 kRK.cons uU9 (
 kRK.cons uVa (
 kRK.cons uVb (
 kRK.cons uVd (
 kRK.cons uVe (
 kRK.cons uVf (
 kRK.cons uVg (
 kRK.cons uVh (
 kRK.cons uVi (
 kRK.cons uVj (
 kRK.cons uVk (
 kRK.cons uVl (
 kRK.cons uVm (
 kRK.cons uVo (
 kRK.cons uVp (
 kRK.cons uVq (
 kRK.cons uVr (
 kRK.cons uVs (
 kRK.cons uVt (
 kRK.cons uVu (
 kRK.cons uVv (
 kRK.cons uVw (
 kRK.cons uVx (
  kRK.nil))))))))))))))))))))))))))))))))))))))))
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
local instance nearStreetCx20:bpB:=⟨2⟩
theorem uVE:kR1 bp0:=Or.inl t0M
theorem uVF:kR1 bp1:=Or.inl t1u
theorem uVQ:kR1 bp2:=Or.inl t2m
theorem uV1:kR1 bp3:=Or.inl t3f
theorem uWc:kR1 bp4:=Or.inl t3j
theorem uWd:kR1 bp5:=Or.inl t3n
theorem uWe:kR1 bp6:=Or.inl t3r
theorem uWf:kR1 bp7:=Or.inl t3v
theorem uWg:kR1 bp8:=Or.inl t3z
theorem uWh:kR1 bp9:=Or.inl t3D
theorem uVG:kR1 bpJ:=Or.inl t0Q
theorem uVH:kR1 bpP:=Or.inl t0U
theorem uVI:kR1 bpV:=Or.inl t0Y
theorem uVJ:kR1 bqb:=Or.inl t02
theorem uVK:kR1 bqh:=Or.inl t06
theorem uVL:kR1 bqn:=Or.inl t1a
theorem uVM:kR1 bqt:=Or.inl t1e
theorem uVN:kR1 bqz:=Or.inl t1i
theorem uVO:kR1 bqF:=Or.inl t1m
theorem uVP:kR1 bqL:=Or.inl t1q
theorem uVR:kR1 bqW:=Or.inl t1y
theorem uVS:kR1 bq2:=Or.inl t1C
theorem uVT:kR1 bq8:=Or.inl t1G
theorem uVU:kR1 bxz:=Or.inl t1K
theorem uVV:kR1 brf:=Or.inl t1O
theorem uVW:kR1 brl:=Or.inl t1S
theorem uVX:kR1 brr:=Or.inl t1W
theorem uVY:kR1 brx:=Or.inl t2a
theorem uVZ:kR1 brD:=Or.inl t2e
theorem uV0:kR1 brJ:=Or.inl t2i
theorem uV2:kR1 brV:=Or.inl t2q
theorem uV3:kR1 br2:=Or.inl t2u
theorem uV4:kR1 br9:=Or.inl t2z
theorem uV5:kR1 bsf:=Or.inl t2D
theorem uV6:kR1 bsq:=Or.inl t2H
theorem uV7:kR1 bsE:=Or.inl t2L
theorem uV8:kR1 bsL:=Or.inl t2P
theorem uV9:kR1 bsW:=Or.inl t2T
theorem uWa:kR1 bs7:=Or.inl t2X
theorem uWb:kR1 btj:=Or.inl t3b
theorem fw3:kRK (bp0 :: kRQ):=
 kRK.cons uVE (
 kRK.cons uVF (
 kRK.cons uVQ (
 kRK.cons uV1 (
 kRK.cons uWc (
 kRK.cons uWd (
 kRK.cons uWe (
 kRK.cons uWf (
 kRK.cons uWg (
 kRK.cons uWh (
 kRK.cons uVG (
 kRK.cons uVH (
 kRK.cons uVI (
 kRK.cons uVJ (
 kRK.cons uVK (
 kRK.cons uVL (
 kRK.cons uVM (
 kRK.cons uVN (
 kRK.cons uVO (
 kRK.cons uVP (
 kRK.cons uVR (
 kRK.cons uVS (
 kRK.cons uVT (
 kRK.cons uVU (
 kRK.cons uVV (
 kRK.cons uVW (
 kRK.cons uVX (
 kRK.cons uVY (
 kRK.cons uVZ (
 kRK.cons uV0 (
 kRK.cons uV2 (
 kRK.cons uV3 (
 kRK.cons uV4 (
 kRK.cons uV5 (
 kRK.cons uV6 (
 kRK.cons uV7 (
 kRK.cons uV8 (
 kRK.cons uV9 (
 kRK.cons uWa (
 kRK.cons uWb (
  kRK.nil))))))))))))))))))))))))))))))))))))))))
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.bpE
open ahk.Dual
open ahk.Certificate.a9e.Section
open baw.avW.Mixed.dQE.kRE
open abk.Protocol abk.a5m abk.a5m.Orbit
theorem uII
  {r:I→K}{g:a5j}{t:Finset K}{B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K}(c:Chord r g t B V F a w)
  (hn:264940000000000000=t.card)(hm:∀z∈t,178276≤(marks r (g z)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144):False:=
 kRO uUl bkd fw3 c hn hm hl hu
end ahk.Certificate.a9e.a9c.aAy.bpE
end
end
