import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def nb:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106216031,8493458,971953871,1000000000,3475000000000,(8766736396703/0x104b2c6a38000000),⟨195312501,0,43402778,0,0,0,43402778,5425348⟩⟩
private theorem a7:Valid nb/\yes nb:=
 ub9 nb (by decide +kernel) (ub8 nb ⟨0,0,0,43402778,0⟩ ⟨43402778,0,0,6,0⟩ (by decide +kernel))
theorem z84:Covers 6 2 6 8 0 (403/50) (81/10):=
 cover_leaf nb a7.1 a7.2
theorem KaU:Covers 6 2 6 8 0 (403/50) (81/10):=z84
def z75:Plan:=⟨(81/10),(41771/5120),2,8,6,2,7,8,0,94278361,8554693,1065533751,1000000000,2827000000000,(6718053113351/0x11dcc65778000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem a8:Valid z75/\yes z75:=
 ub9 z75 (by decide +kernel) (ub8 z75 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z85:Covers 6 2 7 8 0 (81/10) (41771/5120):=
 cover_leaf z75 a8.1 a8.2
def z76:Plan:=⟨(41771/5120),(4207/512),2,8,6,2,7,8,0,94155891,8615928,1065533751,1000000000,2827000000000,(839257290707/0x23b98caef000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem a9:Valid z76/\yes z76:=
 ub9 z76 (by decide +kernel) (ub8 z76 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z86:Covers 6 2 7 8 0 (41771/5120) (4207/512):=
 cover_leaf z76 a9.1 a9.2
theorem z87:Covers 6 2 7 8 0 (81/10) (4207/512):=(join z85 z86)
def z77:Plan:=⟨(4207/512),(4237/512),2,8,6,2,7,8,0,94033011,8677368,1065533751,1000000000,2827000000000,(838756270547/0x23b98caef000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem ab:Valid z77/\yes z77:=
 ub9 z77 (by decide +kernel) (ub8 z77 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z88:Covers 6 2 7 8 0 (4207/512) (4237/512):=
 cover_leaf z77 ab.1 ab.2
def z78:Plan:=⟨(4237/512),(4267/512),2,8,6,2,7,8,0,93910131,8738808,1065533751,1000000000,2827000000000,(838255250387/0x23b98caef000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem ai:Valid z78/\yes z78:=
 ub9 z78 (by decide +kernel) (ub8 z78 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z89:Covers 6 2 7 8 0 (4237/512) (4267/512):=
 cover_leaf z78 ai.1 ai.2
theorem z8a:Covers 6 2 7 8 0 (4207/512) (4267/512):=(join z88 z89)
def z79:Plan:=⟨(4267/512),(4297/512),2,8,6,2,7,8,0,93787251,8800248,1060890899,1000000000,2827000000000,(837754230227/0x2391b31ab000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem aj:Valid z79/\yes z79:=
 ub9 z79 (by decide +kernel) (ub8 z79 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z8b:Covers 6 2 7 8 0 (4267/512) (4297/512):=
 cover_leaf z79 aj.1 aj.2
def z7a:Plan:=⟨(4297/512),(4327/512),2,8,6,2,7,8,0,93664371,8861688,1060890899,1000000000,2827000000000,(837253210067/0x2391b31ab000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem ak:Valid z7a/\yes z7a:=
 ub9 z7a (by decide +kernel) (ub8 z7a ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z8c:Covers 6 2 7 8 0 (4297/512) (4327/512):=
 cover_leaf z7a ak.1 ak.2
theorem z8d:Covers 6 2 7 8 0 (4267/512) (4327/512):=(join z8b z8c)
def z7b:Plan:=⟨(4327/512),(1089/128),2,8,6,2,7,8,0,93545587,8921080,1060890899,1000000000,2827000000000,(836768890579/0x2391b31ab000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem al:Valid z7b/\yes z7b:=
 ub9 z7b (by decide +kernel) (ub8 z7b ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z8e:Covers 6 2 7 8 0 (4327/512) (1089/128):=
 cover_leaf z7b al.1 al.2
def z7c:Plan:=⟨(1089/128),(4385/512),2,8,6,2,7,8,0,93426803,8980472,1060890899,1000000000,2827000000000,(92920507899/0x3f3be913000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem am:Valid z7c/\yes z7c:=
 ub9 z7c (by decide +kernel) (ub8 z7c ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z8f:Covers 6 2 7 8 0 (1089/128) (4385/512):=
 cover_leaf z7c am.1 am.2
theorem z8g:Covers 6 2 7 8 0 (4327/512) (4385/512):=(join z8e z8f)
def z7d:Plan:=⟨(4385/512),(8827/1024),2,8,6,2,7,8,0,93310067,9038840,1060890899,1000000000,2827000000000,(69479957245/0x2f6ceece400000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem ao:Valid z7d/\yes z7d:=
 ub9 z7d (by decide +kernel) (ub8 z7d ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z8h:Covers 6 2 7 8 0 (4385/512) (8827/1024):=
 cover_leaf z7d ao.1 ao.2
def z7e:Plan:=⟨(8827/1024),(2221/256),2,8,6,2,7,8,0,93193331,9097208,1056288332,1000000000,2827000000000,(23147055615/0xfbd6b93000000),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem ap:Valid z7e/\yes z7e:=
 ub9 z7e (by decide +kernel) (ub8 z7e ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem z8i:Covers 6 2 7 8 0 (8827/1024) (2221/256):=
 cover_leaf z7e ap.1 ap.2
theorem z8j:Covers 6 2 7 8 0 (4385/512) (2221/256):=(join z8h z8i)
def z7f:Plan:=⟨(2221/256),(4471/512),2,10,6,2,7,8,0,104889747,9156600,964255220,1000000000,3521977777536,(724194291223/97065108630405120),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aq:Valid z7f/\yes z7f:=
 ub9 z7f (by decide +kernel) (ub8 z7f ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8k:Covers 6 2 7 8 0 (2221/256) (4471/512):=
 cover_leaf z7f aq.1 aq.2
def z7g:Plan:=⟨(4471/512),(1125/128),2,10,6,2,7,8,0,104770963,9215992,960451449,1000000000,3521977777536,(8664618027319/0x1019cf7a08000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem av:Valid z7g/\yes z7g:=
 ub9 z7g (by decide +kernel) (ub8 z7g ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8l:Covers 6 2 7 8 0 (4471/512) (1125/128):=
 cover_leaf z7g av.1 av.2
theorem z8m:Covers 6 2 7 8 0 (2221/256) (1125/128):=(join z8k z8l)
def z7h:Plan:=⟨(1125/128),(1133/128),2,10,6,2,7,8,0,104639891,9281528,960451449,1000000000,3521977777536,(8659310790967/0x1019cf7a08000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aw:Valid z7h/\yes z7h:=
 ub9 z7h (by decide +kernel) (ub8 z7h ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8n:Covers 6 2 7 8 0 (1125/128) (1133/128):=
 cover_leaf z7h aw.1 aw.2
def z7i:Plan:=⟨(1133/128),(1141/128),2,10,6,2,7,8,0,104508819,9347064,960451449,1000000000,3521977777536,(8654003554615/0x1019cf7a08000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aA:Valid z7i/\yes z7i:=
 ub9 z7i (by decide +kernel) (ub8 z7i ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8o:Covers 6 2 7 8 0 (1133/128) (1141/128):=
 cover_leaf z7i aA.1 aA.2
theorem z8p:Covers 6 2 7 8 0 (1125/128) (1141/128):=(join z8n z8o)
def z7j:Plan:=⟨(1141/128),(2299/256),2,10,6,2,7,8,0,104369555,9416696,960451449,1000000000,3521977777536,(8648364615991/0x1019cf7a08000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aB:Valid z7j/\yes z7j:=
 ub9 z7j (by decide +kernel) (ub8 z7j ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8q:Covers 6 2 7 8 0 (1141/128) (2299/256):=
 cover_leaf z7j aB.1 aB.2
def z7k:Plan:=⟨(2299/256),(579/64),2,10,6,2,7,8,0,104230293,9486327,956677570,1000000000,3521977777536,(8642725758349/0x10099d5e90000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aC:Valid z7k/\yes z7k:=
 ub9 z7k (by decide +kernel) (ub8 z7k ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8r:Covers 6 2 7 8 0 (2299/256) (579/64):=
 cover_leaf z7k aC.1 aC.2
theorem z8s:Covers 6 2 7 8 0 (1141/128) (579/64):=(join z8q z8r)
def z7l:Plan:=⟨(579/64),(1167/128),2,10,6,2,7,8,0,104082837,9560055,956677570,1000000000,3521977777536,(8636755117453/0x10099d5e90000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aD:Valid z7l/\yes z7l:=
 ub9 z7l (by decide +kernel) (ub8 z7l ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8t:Covers 6 2 7 8 0 (579/64) (1167/128):=
 cover_leaf z7l aD.1 aD.2
def z7m:Plan:=⟨(1167/128),(147/16),2,10,6,2,7,8,0,103935381,9633783,956677570,1000000000,3521977777536,(8630784476557/0x10099d5e90000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aF:Valid z7m/\yes z7m:=
 ub9 z7m (by decide +kernel) (ub8 z7m ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8u:Covers 6 2 7 8 0 (1167/128) (147/16):=
 cover_leaf z7m aF.1 aF.2
theorem z8v:Covers 6 2 7 8 0 (579/64) (147/16):=(join z8t z8u)
def z7n:Plan:=⟨(147/16),(9485/1024),2,10,6,2,7,8,0,103777685,9712631,952933232,1000000000,3521977777536,(477998723027/0xe3326dc0000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aG:Valid z7n/\yes z7n:=
 ub9 z7n (by decide +kernel) (ub8 z7n ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8w:Covers 6 2 7 8 0 (147/16) (9485/1024):=
 cover_leaf z7n aG.1 aG.2
def z7o:Plan:=⟨(9485/1024),(4781/512),2,10,6,2,7,8,0,103619989,9791479,952933232,1000000000,3521977777536,(477651003347/0xe3326dc0000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aH:Valid z7o/\yes z7o:=
 ub9 z7o (by decide +kernel) (ub8 z7o ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8x:Covers 6 2 7 8 0 (9485/1024) (4781/512):=
 cover_leaf z7o aH.1 aH.2
theorem z8y:Covers 6 2 7 8 0 (147/16) (4781/512):=(join z8w z8x)
def z7p:Plan:=⟨(4781/512),(9643/1024),2,10,6,2,7,8,0,103454101,9874423,952933232,1000000000,3521977777536,(477285220307/0xe3326dc0000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aI:Valid z7p/\yes z7p:=
 ub9 z7p (by decide +kernel) (ub8 z7p ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8z:Covers 6 2 7 8 0 (4781/512) (9643/1024):=
 cover_leaf z7p aI.1 aI.2
def z7q:Plan:=⟨(9643/1024),(2431/256),2,10,6,2,7,8,0,103288213,9957367,952933232,1000000000,3521977777536,(476919437267/0xe3326dc0000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aJ:Valid z7q/\yes z7q:=
 ub9 z7q (by decide +kernel) (ub8 z7q ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8A:Covers 6 2 7 8 0 (9643/1024) (2431/256):=
 cover_leaf z7q aJ.1 aJ.2
theorem z8B:Covers 6 2 7 8 0 (4781/512) (2431/256):=(join z8z z8A)
def z7r:Plan:=⟨(2431/256),(613/64),2,10,6,2,7,8,0,103116181,10043383,949218090,1000000000,3521977777536,(476540106707/0xe24faca8000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aK:Valid z7r/\yes z7r:=
 ub9 z7r (by decide +kernel) (ub8 z7r ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8C:Covers 6 2 7 8 0 (2431/256) (613/64):=
 cover_leaf z7r aK.1 aK.2
def z7s:Plan:=⟨(613/64),(2473/256),2,10,6,2,7,8,0,102944149,10129399,949218090,1000000000,3521977777536,(476160776147/0xe24faca8000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aL:Valid z7s/\yes z7s:=
 ub9 z7s (by decide +kernel) (ub8 z7s ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8D:Covers 6 2 7 8 0 (613/64) (2473/256):=
 cover_leaf z7s aL.1 aL.2
theorem z8E:Covers 6 2 7 8 0 (2431/256) (2473/256):=(join z8C z8D)
def z7t:Plan:=⟨(2473/256),(9979/1024),2,10,6,2,7,8,0,102765973,10218487,949218090,1000000000,3521977777536,(475767898067/0xe24faca8000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aM:Valid z7t/\yes z7t:=
 ub9 z7t (by decide +kernel) (ub8 z7t ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8F:Covers 6 2 7 8 0 (2473/256) (9979/1024):=
 cover_leaf z7t aM.1 aM.2
def z7u:Plan:=⟨(9979/1024),(5033/512),2,10,6,2,7,8,0,102587797,10307575,945531803,1000000000,3521977777536,(2845624339673/0x548981688000000),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem aN:Valid z7u/\yes z7u:=
 ub9 z7u (by decide +kernel) (ub8 z7u ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem z8G:Covers 6 2 7 8 0 (9979/1024) (5033/512):=
 cover_leaf z7u aN.1 aN.2
theorem z8H:Covers 6 2 7 8 0 (2473/256) (5033/512):=(join z8F z8G)
def z7v:Plan:=⟨(5033/512),(2539/256),2,10,6,2,7,8,0,102403477,10399735,945531803,1000000000,3521977777536,(2843237487833/0x548981688000000),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem aO:Valid z7v/\yes z7v:=
 ub9 z7v (by decide +kernel) (ub8 z7v ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem z8I:Covers 6 2 7 8 0 (5033/512) (2539/256):=
 cover_leaf z7v aO.1 aO.2
def z7w:Plan:=⟨(2539/256),(5123/512),2,10,6,2,7,8,0,102219159,10491894,941874037,1000000000,3521977777536,(710212665473/94812144981245952),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem aP:Valid z7w/\yes z7w:=
 ub9 z7w (by decide +kernel) (ub8 z7w ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem z8J:Covers 6 2 7 8 0 (2539/256) (5123/512):=
 cover_leaf z7w aP.1 aP.2
theorem z8K:Covers 6 2 7 8 0 (5033/512) (5123/512):=(join z8I z8J)
def z7x:Plan:=⟨(5123/512),(10337/1024),2,10,6,2,7,8,0,102032791,10585078,941874037,1000000000,3521977777536,(709609322369/94812144981245952),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem aQ:Valid z7x/\yes z7x:=
 ub9 z7x (by decide +kernel) (ub8 z7x ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem z8L:Covers 6 2 7 8 0 (5123/512) (10337/1024):=
 cover_leaf z7x aQ.1 aQ.2
def z7y:Plan:=⟨(10337/1024),(2607/256),2,10,6,2,7,8,0,101846423,10678262,941874037,1000000000,3521977777536,(709005979265/94812144981245952),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem aR:Valid z7y/\yes z7y:=
 ub9 z7y (by decide +kernel) (ub8 z7y ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem z8M:Covers 6 2 7 8 0 (10337/1024) (2607/256):=
 cover_leaf z7y aR.1 aR.2
theorem z8N:Covers 6 2 7 8 0 (5123/512) (2607/256):=(join z8L z8M)
def z7z:Plan:=⟨(2607/256),(1315/128),2,10,6,2,7,8,0,101658007,10772470,938244461,1000000000,3521977777536,(33129654937/0xfba8226a80000),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem aS:Valid z7z/\yes z7z:=
 ub9 z7z (by decide +kernel) (ub8 z7z ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem z8O:Covers 6 2 7 8 0 (2607/256) (1315/128):=
 cover_leaf z7z aS.1 aS.2
def z7A:Plan:=⟨(1315/128),(2653/256),2,10,6,2,7,8,0,101469591,10866678,938244461,1000000000,3521977777536,(33101639833/0xfba8226a80000),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem aT:Valid z7A/\yes z7A:=
 ub9 z7A (by decide +kernel) (ub8 z7A ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem z8P:Covers 6 2 7 8 0 (1315/128) (2653/256):=
 cover_leaf z7A aT.1 aT.2
theorem z8Q:Covers 6 2 7 8 0 (2607/256) (2653/256):=(join z8O z8P)
def z7B:Plan:=⟨(2653/256),(10705/1024),2,10,6,2,7,8,0,101279127,10961910,938244461,1000000000,3521977777792,(4724760031/632456115388416),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem aU:Valid z7B/\yes z7B:=
 ub9 z7B (by decide +kernel) (ub8 z7B ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem z8R:Covers 6 2 7 8 0 (2653/256) (10705/1024):=
 cover_leaf z7B aU.1 aU.2
def z7C:Plan:=⟨(10705/1024),(5399/512),2,10,6,2,7,8,0,101088663,11057142,934642752,1000000000,3521977777792,(33045000601/0xfab0d32000000),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem aV:Valid z7C/\yes z7C:=
 ub9 z7C (by decide +kernel) (ub8 z7C ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem z8S:Covers 6 2 7 8 0 (10705/1024) (5399/512):=
 cover_leaf z7C aV.1 aV.2
theorem z8T:Covers 6 2 7 8 0 (2653/256) (5399/512):=(join z8R z8S)
def z7D:Plan:=⟨(5399/512),(5445/512),2,10,6,2,7,8,0,100900247,11151350,934642752,1000000000,3521977777792,(33016985497/0xfab0d32000000),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem aW:Valid z7D/\yes z7D:=
 ub9 z7D (by decide +kernel) (ub8 z7D ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem z8U:Covers 6 2 7 8 0 (5399/512) (5445/512):=
 cover_leaf z7D aW.1 aW.2
def z7E:Plan:=⟨(5445/512),(5491/512),2,10,6,2,7,8,0,100711831,11245558,934642752,1000000000,3521977777792,(32988970393/0xfab0d32000000),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem aX:Valid z7E/\yes z7E:=
 ub9 z7E (by decide +kernel) (ub8 z7E ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem z8V:Covers 6 2 7 8 0 (5445/512) (5491/512):=
 cover_leaf z7E aX.1 aX.2
theorem z8W:Covers 6 2 7 8 0 (5399/512) (5491/512):=(join z8U z8V)
def z7F:Plan:=⟨(5491/512),(11073/1024),2,10,6,2,7,8,0,100525463,11338742,931068589,1000000000,3521977777792,(0xf50681a38b/0x1f376d015000000),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem aY:Valid z7F/\yes z7F:=
 ub9 z7F (by decide +kernel) (ub8 z7F ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem z8X:Covers 6 2 7 8 0 (5491/512) (11073/1024):=
 cover_leaf z7F aY.1 aY.2
def z7G:Plan:=⟨(11073/1024),(2791/256),2,10,6,2,7,8,0,100339095,11431926,931068589,1000000000,3521977777792,(350502867929/0xa67cf007000000),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem aZ:Valid z7G/\yes z7G:=
 ub9 z7G (by decide +kernel) (ub8 z7G ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem z8Y:Covers 6 2 7 8 0 (11073/1024) (2791/256):=
 cover_leaf z7G aZ.1 aZ.2
theorem z8Z:Covers 6 2 7 8 0 (5491/512) (2791/256):=(join z8X z8Y)
def z7H:Plan:=⟨(2791/256),(11255/1024),2,10,6,2,7,8,0,100152727,11525110,931068589,1000000000,3521977777536,(0xf49f16538b/0x1f376d015000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem a_:Valid z7H/\yes z7H:=
 ub9 z7H (by decide +kernel) (ub8 z7H ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z90:Covers 6 2 7 8 0 (2791/256) (11255/1024):=
 cover_leaf z7H a_.1 a_.2
def z7I:Plan:=⟨(11255/1024),(5673/512),2,10,6,2,7,8,0,99966361,11618293,927521658,1000000000,3521977777536,(0xf46b60cfe9/0x1f18fb74a000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem b7:Valid z7I/\yes z7I:=
 ub9 z7I (by decide +kernel) (ub8 z7I ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z91:Covers 6 2 7 8 0 (11255/1024) (5673/512):=
 cover_leaf z7I b7.1 b7.2
theorem z92:Covers 6 2 7 8 0 (2791/256) (5673/512):=(join z90 z91)
def z7J:Plan:=⟨(5673/512),(5721/512),2,10,6,2,7,8,0,99769753,11716597,927521658,1000000000,3521977777536,(0xf434d3cfe9/0x1f18fb74a000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem b9:Valid z7J/\yes z7J:=
 ub9 z7J (by decide +kernel) (ub8 z7J ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z93:Covers 6 2 7 8 0 (5673/512) (5721/512):=
 cover_leaf z7J b9.1 b9.2
def z7K:Plan:=⟨(5721/512),(5769/512),2,10,6,2,7,8,0,99573145,11814901,924001649,1000000000,3521977777536,(0xf3729f99bf/0x1efac50f9000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem ba:Valid z7K/\yes z7K:=
 ub9 z7K (by decide +kernel) (ub8 z7K ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z94:Covers 6 2 7 8 0 (5721/512) (5769/512):=
 cover_leaf z7K ba.1 ba.2
theorem z95:Covers 6 2 7 8 0 (5673/512) (5769/512):=(join z93 z94)
def z7L:Plan:=⟨(5769/512),(1455/128),2,10,6,2,7,8,0,99364249,11919349,924001649,1000000000,3521977777536,(0xf339dbc9bf/0x1efac50f9000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem be:Valid z7L/\yes z7L:=
 ub9 z7L (by decide +kernel) (ub8 z7L ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z96:Covers 6 2 7 8 0 (5769/512) (1455/128):=
 cover_leaf z7L be.1 be.2
def z7M:Plan:=⟨(1455/128),(5871/512),2,10,6,2,7,8,0,99155353,12023797,924001649,1000000000,3521977777536,(0xf30117f9bf/0x1efac50f9000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bf:Valid z7M/\yes z7M:=
 ub9 z7M (by decide +kernel) (ub8 z7M ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z97:Covers 6 2 7 8 0 (1455/128) (5871/512):=
 cover_leaf z7M bf.1 bf.2
theorem z98:Covers 6 2 7 8 0 (5769/512) (5871/512):=(join z96 z97)
def z7N:Plan:=⟨(5871/512),(1481/128),2,10,6,2,7,8,0,98938265,12132341,920508256,1000000000,3521977777536,(0xf2c61a49bf/0x1edcc9260000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bj:Valid z7N/\yes z7N:=
 ub9 z7N (by decide +kernel) (ub8 z7N ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z99:Covers 6 2 7 8 0 (5871/512) (1481/128):=
 cover_leaf z7N bj.1 bj.2
def z7O:Plan:=⟨(1481/128),(5977/512),2,10,6,2,7,8,0,98721177,12240885,920508256,1000000000,3521977777536,(115746221447/0x36ddd760000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bl:Valid z7O/\yes z7O:=
 ub9 z7O (by decide +kernel) (ub8 z7O ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9a:Covers 6 2 7 8 0 (1481/128) (5977/512):=
 cover_leaf z7O bl.1 bl.2
theorem z9b:Covers 6 2 7 8 0 (5871/512) (5977/512):=(join z99 z9a)
def z7P:Plan:=⟨(5977/512),(377/32),2,10,6,2,7,8,0,98495897,12353525,917041179,1000000000,3521977777536,(2076799792321/0x3d7e0e1e6000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bm:Valid z7P/\yes z7P:=
 ub9 z7P (by decide +kernel) (ub8 z7P ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9c:Covers 6 2 7 8 0 (5977/512) (377/32):=
 cover_leaf z7P bm.1 bm.2
def z7Q:Plan:=⟨(377/32),(6087/512),2,10,6,2,7,8,0,98270617,12466165,917041179,1000000000,3521977777536,(2074791111361/0x3d7e0e1e6000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bo:Valid z7Q/\yes z7Q:=
 ub9 z7Q (by decide +kernel) (ub8 z7Q ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9d:Covers 6 2 7 8 0 (377/32) (6087/512):=
 cover_leaf z7Q bo.1 bo.2
theorem z9e:Covers 6 2 7 8 0 (5977/512) (6087/512):=(join z9c z9d)
def z7R:Plan:=⟨(6087/512),(12287/1024),2,10,6,2,7,8,0,98039193,12581877,917041179,1000000000,3521977777536,(2072727648193/0x3d7e0e1e6000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bq:Valid z7R/\yes z7R:=
 ub9 z7R (by decide +kernel) (ub8 z7R ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9f:Covers 6 2 7 8 0 (6087/512) (12287/1024):=
 cover_leaf z7R bq.1 bq.2
def z7S:Plan:=⟨(12287/1024),(775/64),2,10,6,2,7,8,0,97807771,12697588,913600121,1000000000,3521977777536,(8282656811431/0xf50bf1208000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bt:Valid z7S/\yes z7S:=
 ub9 z7S (by decide +kernel) (ub8 z7S ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9g:Covers 6 2 7 8 0 (12287/1024) (775/64):=
 cover_leaf z7S bt.1 bt.2
theorem z9h:Covers 6 2 7 8 0 (6087/512) (775/64):=(join z9f z9g)
def z7T:Plan:=⟨(775/64),(6257/512),2,10,6,2,7,8,0,97574299,12814324,913600121,1000000000,3521977777536,(8274329915815/0xf50bf1208000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bu:Valid z7T/\yes z7T:=
 ub9 z7T (by decide +kernel) (ub8 z7T ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9i:Covers 6 2 7 8 0 (775/64) (6257/512):=
 cover_leaf z7T bu.1 bu.2
def z7U:Plan:=⟨(6257/512),(3157/256),2,10,6,2,7,8,0,97340827,12931060,910184790,1000000000,3521977777536,(229115804417/0x6c80a2ac000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bx:Valid z7U/\yes z7U:=
 ub9 z7U (by decide +kernel) (ub8 z7U ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9j:Covers 6 2 7 8 0 (6257/512) (3157/256):=
 cover_leaf z7U bx.1 bx.2
theorem z9k:Covers 6 2 7 8 0 (775/64) (3157/256):=(join z9i z9j)
def z7V:Plan:=⟨(3157/256),(6371/512),2,10,6,2,7,8,0,97107355,13047796,910184790,1000000000,3521977777536,(228889375489/0x6c80a2ac000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bA:Valid z7V/\yes z7V:=
 ub9 z7V (by decide +kernel) (ub8 z7V ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9l:Covers 6 2 7 8 0 (3157/256) (6371/512):=
 cover_leaf z7V bA.1 bA.2
def z7W:Plan:=⟨(6371/512),(1607/128),2,10,6,2,7,8,0,96873883,13164532,906794900,1000000000,3521977777536,(228662946561/0x6c192f28000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bB:Valid z7W/\yes z7W:=
 ub9 z7W (by decide +kernel) (ub8 z7W ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9m:Covers 6 2 7 8 0 (6371/512) (1607/128):=
 cover_leaf z7W bB.1 bB.2
theorem z9n:Covers 6 2 7 8 0 (3157/256) (1607/128):=(join z9l z9m)
def z7X:Plan:=⟨(1607/128),(1621/128),2,10,6,2,7,8,0,96644507,13279220,906794900,1000000000,3521977777536,(685321470211/91280963429990400),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bC:Valid z7X/\yes z7X:=
 ub9 z7X (by decide +kernel) (ub8 z7X ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9o:Covers 6 2 7 8 0 (1607/128) (1621/128):=
 cover_leaf z7X bC.1 bC.2
def z7Y:Plan:=⟨(1621/128),(1635/128),2,10,6,2,7,8,0,96415131,13393908,903430166,1000000000,3521977777536,(910924750477/0x1aeca00b0000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bD:Valid z7Y/\yes z7Y:=
 ub9 z7Y (by decide +kernel) (ub8 z7Y ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9p:Covers 6 2 7 8 0 (1621/128) (1635/128):=
 cover_leaf z7Y bD.1 bD.2
theorem z9q:Covers 6 2 7 8 0 (1607/128) (1635/128):=(join z9o z9p)
def z7Z:Plan:=⟨(1635/128),(13191/1024),2,10,6,2,7,8,0,96187803,13507572,903430166,1000000000,3521977777536,(910062798477/0x1aeca00b0000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bE:Valid z7Z/\yes z7Z:=
 ub9 z7Z (by decide +kernel) (ub8 z7Z ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9r:Covers 6 2 7 8 0 (1635/128) (13191/1024):=
 cover_leaf z7Z bE.1 bE.2
def z80:Plan:=⟨(13191/1024),(6651/512),2,10,6,2,7,8,0,95960475,13621236,903430166,1000000000,3521977777536,(909200846477/0x1aeca00b0000000),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem bF:Valid z80/\yes z80:=
 ub9 z80 (by decide +kernel) (ub8 z80 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem z9s:Covers 6 2 7 8 0 (13191/1024) (6651/512):=
 cover_leaf z80 bF.1 bF.2
theorem z9t:Covers 6 2 7 8 0 (1635/128) (6651/512):=(join z9r z9s)
def z81:Plan:=⟨(6651/512),(13429/1024),1,8,6,2,7,8,0,77388190,13751283,1033861811,1000000000,2317749996544,(2038257675749/0x8aa6d412c000000),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem bG:Valid z81/\yes z81:=
 ub9 z81 (by decide +kernel) (ub8 z81 ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem z9u:Covers 6 2 7 8 0 (6651/512) (13429/1024):=
 cover_leaf z81 bG.1 bG.2
def z82:Plan:=⟨(13429/1024),(3389/256),1,8,6,2,7,8,0,77258142,13881331,1029490299,1000000000,2317749996544,(2036840770277/0x8a10be94c000000),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem bH:Valid z82/\yes z82:=
 ub9 z82 (by decide +kernel) (ub8 z82 ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem z9v:Covers 6 2 7 8 0 (13429/1024) (3389/256):=
 cover_leaf z82 bH.1 bH.2
theorem z9w:Covers 6 2 7 8 0 (6651/512) (3389/256):=(join z9u z9v)
def z83:Plan:=⟨(3389/256),(1979/100),0,6,6,2,7,8,0,70891199,20751300,880558496,1000000000,1807199997696,(271100640219/0x1a3e20d00000000),⟨101562501,11284723,11284723,0,0,156944445,0,19618056⟩⟩
private theorem bI:Valid z83/\yes z83:=
 ub9 z83 (by decide +kernel) (ub8 z83 ⟨0,0,156944445,0,0⟩ ⟨11284723,0,156944445,0,0⟩ (by decide +kernel))
theorem z9x:Covers 6 2 7 8 0 (3389/256) (1979/100):=
 cover_leaf z83 bI.1 bI.2
theorem KaV:Covers 6 2 7 8 0 (81/10) (1979/100):=(join (join (join (join z87 (join z8a z8d)) (join (join z8g z8j) (join z8m z8p))) (join (join (join z8s z8v) (join z8y z8B)) (join (join z8E z8H) (join z8K z8N)))) (join (join (join (join z8Q z8T) (join z8W z8Z)) (join (join z92 z95) (join z98 z9b))) (join (join (join z9e z9h) (join z9k z9n)) (join (join z9q z9t) (join z9w z9x)))))
