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
def z9y:Plan:=⟨(10485748/1048575),(5426375113/536870400),2,6,8,4,7,10,0,78375769,10598389,1140395662,1000000000,2253000000000,(348846434347/98396559498018816),⟨60763889,8680556,8680556,0,342287699,0,342287699,0⟩⟩
private theorem a7:Valid z9y/\yes z9y:=
 ub9 z9y (by decide +kernel) (ub8 z9y ⟨0,0,0,342287699,342287699⟩ ⟨8680556,0,0,342287699,342287699⟩ (by decide +kernel))
theorem zac:Covers 8 4 7 10 0 (10485748/1048575) (5426375113/536870400):=
 cover_leaf z9y a7.1 a7.2
def z9z:Plan:=⟨(5426375113/536870400),(2615/256),2,10,8,4,7,10,0,101780887,10711030,941874037,1000000000,3523857142272,(708793814657/94812144981245952),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem a8:Valid z9z/\yes z9z:=
 ub9 z9z (by decide +kernel) (ub8 z9z ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zad:Covers 8 4 7 10 0 (5426375113/536870400) (2615/256):=
 cover_leaf z9z a8.1 a8.2
theorem zae:Covers 8 4 7 10 0 (10485748/1048575) (2615/256):=(join zac zad)
def z9A:Plan:=⟨(2615/256),(2639/256),2,10,8,4,7,10,0,101584279,10809334,938244461,1000000000,3523857142272,(33118692505/0xfba8226a80000),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem a9:Valid z9A/\yes z9A:=
 ub9 z9A (by decide +kernel) (ub8 z9A ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zaf:Covers 8 4 7 10 0 (2615/256) (2639/256):=
 cover_leaf z9A a9.1 a9.2
def z9B:Plan:=⟨(2639/256),(2663/256),2,10,8,4,7,10,0,101387671,10907638,938244461,1000000000,3523857142272,(33089459353/0xfba8226a80000),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem ab:Valid z9B/\yes z9B:=
 ub9 z9B (by decide +kernel) (ub8 z9B ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zag:Covers 8 4 7 10 0 (2639/256) (2663/256):=
 cover_leaf z9B ab.1 ab.2
theorem zah:Covers 8 4 7 10 0 (2615/256) (2663/256):=(join zaf zag)
def z9C:Plan:=⟨(2663/256),(2687/256),2,10,8,4,7,10,0,101191063,11005942,938244461,1000000000,3523857142272,(33060226201/0xfba8226a80000),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem ai:Valid z9C/\yes z9C:=
 ub9 z9C (by decide +kernel) (ub8 z9C ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zai:Covers 8 4 7 10 0 (2663/256) (2687/256):=
 cover_leaf z9C ai.1 ai.2
def z9D:Plan:=⟨(2687/256),(2711/256),2,10,8,4,7,10,0,100994455,11104246,934642752,1000000000,3523857142272,(33030993049/0xfab0d32000000),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem aj:Valid z9D/\yes z9D:=
 ub9 z9D (by decide +kernel) (ub8 z9D ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zaj:Covers 8 4 7 10 0 (2687/256) (2711/256):=
 cover_leaf z9D aj.1 aj.2
theorem zak:Covers 8 4 7 10 0 (2663/256) (2711/256):=(join zai zaj)
def z9E:Plan:=⟨(2711/256),(5469/512),2,10,8,4,7,10,0,100801943,11200502,934642752,1000000000,3523857142272,(33002368921/0xfab0d32000000),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem ak:Valid z9E/\yes z9E:=
 ub9 z9E (by decide +kernel) (ub8 z9E ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zal:Covers 8 4 7 10 0 (2711/256) (5469/512):=
 cover_leaf z9E ak.1 ak.2
def z9F:Plan:=⟨(5469/512),(1379/128),2,10,8,4,7,10,0,100609431,11296758,931068589,1000000000,3523857142272,(350922339289/0xa67cf007000000),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem al:Valid z9F/\yes z9F:=
 ub9 z9F (by decide +kernel) (ub8 z9F ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zam:Covers 8 4 7 10 0 (5469/512) (1379/128):=
 cover_leaf z9F al.1 al.2
theorem zan:Covers 8 4 7 10 0 (2711/256) (1379/128):=(join zal zam)
def z9G:Plan:=⟨(1379/128),(11125/1024),2,10,8,4,7,10,0,100418967,11391990,931068589,1000000000,3523857142272,(116875600883/0x377efaad000000),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem am:Valid z9G/\yes z9G:=
 ub9 z9G (by decide +kernel) (ub8 z9G ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zao:Covers 8 4 7 10 0 (1379/128) (11125/1024):=
 cover_leaf z9G am.1 am.2
def z9H:Plan:=⟨(11125/1024),(5609/512),2,10,8,4,7,10,0,100228503,11487222,931068589,1000000000,3523857142272,(350331266009/0xa67cf007000000),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem ao:Valid z9H/\yes z9H:=
 ub9 z9H (by decide +kernel) (ub8 z9H ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem zap:Covers 8 4 7 10 0 (11125/1024) (5609/512):=
 cover_leaf z9H ao.1 ao.2
theorem zaq:Covers 8 4 7 10 0 (1379/128) (5609/512):=(join zao zap)
def z9I:Plan:=⟨(5609/512),(11313/1024),2,10,8,4,7,10,0,100033945,11584501,927521658,1000000000,3520682537280,(0xf47e2147e9/0x1f18fb74a000000),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem ap:Valid z9I/\yes z9I:=
 ub9 z9I (by decide +kernel) (ub8 z9I ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem zar:Covers 8 4 7 10 0 (5609/512) (11313/1024):=
 cover_leaf z9I ap.1 ap.2
def z9J:Plan:=⟨(11313/1024),(713/64),2,10,8,4,7,10,0,99839385,11681781,927521658,1000000000,3520682537280,(116575828193/0x3748db7a000000),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem aq:Valid z9J/\yes z9J:=
 ub9 z9J (by decide +kernel) (ub8 z9J ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem zas:Covers 8 4 7 10 0 (11313/1024) (713/64):=
 cover_leaf z9J aq.1 aq.2
theorem zau:Covers 8 4 7 10 0 (5609/512) (713/64):=(join zar zas)
def z9K:Plan:=⟨(713/64),(11509/1024),2,10,8,4,7,10,0,99632537,11785205,927521658,1000000000,3520682537280,(0xf40ec167e9/0x1f18fb74a000000),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem av:Valid z9K/\yes z9K:=
 ub9 z9K (by decide +kernel) (ub8 z9K ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem zav:Covers 8 4 7 10 0 (713/64) (11509/1024):=
 cover_leaf z9K av.1 av.2
def z9L:Plan:=⟨(11509/1024),(5805/512),2,10,8,4,7,10,0,99425689,11888629,924001649,1000000000,3520682537280,(0xf34a8dd9bf/0x1efac50f9000000),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem aw:Valid z9L/\yes z9L:=
 ub9 z9L (by decide +kernel) (ub8 z9L ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem zaw:Covers 8 4 7 10 0 (11509/1024) (5805/512):=
 cover_leaf z9L aw.1 aw.2
theorem zax:Covers 8 4 7 10 0 (713/64) (5805/512):=(join zav zaw)
def z9M:Plan:=⟨(5805/512),(2929/256),2,10,8,4,7,10,0,99208601,11997173,924001649,1000000000,3520682537280,(0xf30f9029bf/0x1efac50f9000000),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem aA:Valid z9M/\yes z9M:=
 ub9 z9M (by decide +kernel) (ub8 z9M ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem zay:Covers 8 4 7 10 0 (5805/512) (2929/256):=
 cover_leaf z9M aA.1 aA.2
def z9N:Plan:=⟨(2929/256),(5911/512),2,10,8,4,7,10,0,98991513,12105717,920508256,1000000000,3520682537280,(347649484949/0xa4998620000000),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem aB:Valid z9N/\yes z9N:=
 ub9 z9N (by decide +kernel) (ub8 z9N ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem zaA:Covers 8 4 7 10 0 (2929/256) (5911/512):=
 cover_leaf z9N aB.1 aB.2
theorem zaB:Covers 8 4 7 10 0 (5805/512) (5911/512):=(join zay zaA)
def z9O:Plan:=⟨(5911/512),(1979/100),0,6,8,4,7,10,0,70891199,20751300,880558496,1000000000,1701857140672,(271100640219/0x1a3e20d00000000),⟨0,0,0,0,0,148189485,0,14818949⟩⟩
private theorem aC:Valid z9O/\yes z9O:=
 ub9 z9O (by decide +kernel) (ub8 z9O ⟨0,0,148189485,0,0⟩ ⟨0,0,148189485,0,0⟩ (by decide +kernel))
theorem zaC:Covers 8 4 7 10 0 (5911/512) (1979/100):=
 cover_leaf z9O aC.1 aC.2
theorem KaW:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):=(join (join (join zae zah) (join zak zan)) (join (join zaq zau) (join zax (join zaB zaC))))
def z9P:Plan:=⟨(527/50),(136081/12800),2,10,8,6,9,10,1,100907457,11147745,934642752,1000000000,3524124993472,(264144460271/0x7d586990000000),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem aD:Valid z9P/\yes z9P:=
 ub9 z9P (by decide +kernel) (ub8 z9P ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem zaD:Covers 8 6 9 10 1 (527/50) (136081/12800):=
 cover_leaf z9P aD.1 aD.2
def z9Q:Plan:=⟨(136081/12800),(2745/256),2,10,8,6,9,10,1,100715927,11243510,934642752,1000000000,3524124993472,(32989579417/0xfab0d32000000),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem aF:Valid z9Q/\yes z9Q:=
 ub9 z9Q (by decide +kernel) (ub8 z9Q ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem zaE:Covers 8 6 9 10 1 (136081/12800) (2745/256):=
 cover_leaf z9Q aF.1 aF.2
theorem zaF:Covers 8 6 9 10 1 (527/50) (2745/256):=(join zaD zaE)
def z9R:Plan:=⟨(2745/256),(11073/1024),2,10,8,6,9,10,1,100525463,11338742,931068589,1000000000,3524124993472,(0xf50681a38b/0x1f376d015000000),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem aG:Valid z9R/\yes z9R:=
 ub9 z9R (by decide +kernel) (ub8 z9R ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem zaG:Covers 8 6 9 10 1 (2745/256) (11073/1024):=
 cover_leaf z9R aG.1 aG.2
def z9S:Plan:=⟨(11073/1024),(5583/512),2,10,8,6,9,10,1,100334999,11433974,931068589,1000000000,3524124993472,(0xf4d1a90b8b/0x1f376d015000000),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem aH:Valid z9S/\yes z9S:=
 ub9 z9S (by decide +kernel) (ub8 z9S ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem zaH:Covers 8 6 9 10 1 (11073/1024) (5583/512):=
 cover_leaf z9S aH.1 aH.2
theorem zaI:Covers 8 6 9 10 1 (2745/256) (5583/512):=(join zaG zaH)
def z9T:Plan:=⟨(5583/512),(11259/1024),2,10,8,6,9,10,1,100144535,11529206,931068589,1000000000,3521694439680,(0xf49cd0738b/0x1f376d015000000),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem aI:Valid z9T/\yes z9T:=
 ub9 z9T (by decide +kernel) (ub8 z9T ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem zaJ:Covers 8 6 9 10 1 (5583/512) (11259/1024):=
 cover_leaf z9T aI.1 aI.2
def z9U:Plan:=⟨(11259/1024),(1419/128),2,10,8,6,9,10,1,99954073,11624437,927521658,1000000000,3521694439680,(0xf467f7ffe9/0x1f18fb74a000000),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem aJ:Valid z9U/\yes z9U:=
 ub9 z9U (by decide +kernel) (ub8 z9U ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem zaK:Covers 8 6 9 10 1 (11259/1024) (1419/128):=
 cover_leaf z9U aJ.1 aJ.2
theorem zaL:Covers 8 6 9 10 1 (5583/512) (1419/128):=(join zaJ zaK)
def z9V:Plan:=⟨(1419/128),(5725/512),2,10,8,6,9,10,1,99753369,11724789,927521658,1000000000,3524124991488,(349594016419/0xa5da926e000000),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem aK:Valid z9V/\yes z9V:=
 ub9 z9V (by decide +kernel) (ub8 z9V ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem zaM:Covers 8 6 9 10 1 (1419/128) (5725/512):=
 cover_leaf z9V aK.1 aK.2
def z9W:Plan:=⟨(5725/512),(2887/256),2,10,8,6,9,10,1,99552665,11825141,924001649,1000000000,3524124991488,(0xf36d0ee9bf/0x1efac50f9000000),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem aL:Valid z9W/\yes z9W:=
 ub9 z9W (by decide +kernel) (ub8 z9W ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem zaN:Covers 8 6 9 10 1 (5725/512) (2887/256):=
 cover_leaf z9W aL.1 aL.2
theorem zaO:Covers 8 6 9 10 1 (1419/128) (2887/256):=(join zaM zaN)
def z9X:Plan:=⟨(2887/256),(11651/1024),2,10,8,6,9,10,1,99341721,11930613,924001649,1000000000,3521694439680,(3912153757/522545233133568),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem aM:Valid z9X/\yes z9X:=
 ub9 z9X (by decide +kernel) (ub8 z9X ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem zaP:Covers 8 6 9 10 1 (2887/256) (11651/1024):=
 cover_leaf z9X aM.1 aM.2
def z9Y:Plan:=⟨(11651/1024),(5877/512),2,10,8,6,9,10,1,99130777,12036085,924001649,1000000000,3521694439680,(0xf2fa6a59bf/0x1efac50f9000000),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem aN:Valid z9Y/\yes z9Y:=
 ub9 z9Y (by decide +kernel) (ub8 z9Y ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem zaQ:Covers 8 6 9 10 1 (11651/1024) (5877/512):=
 cover_leaf z9Y aN.1 aN.2
theorem zaR:Covers 8 6 9 10 1 (2887/256) (5877/512):=(join zaP zaQ)
def z9Z:Plan:=⟨(5877/512),(11861/1024),2,10,8,6,9,10,1,98911641,12145653,920508256,1000000000,3524124991488,(347528106133/0xa4998620000000),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem aO:Valid z9Z/\yes z9Z:=
 ub9 z9Z (by decide +kernel) (ub8 z9Z ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem zaS:Covers 8 6 9 10 1 (5877/512) (11861/1024):=
 cover_leaf z9Z aO.1 aO.2
def za0:Plan:=⟨(11861/1024),(187/16),2,10,8,6,9,10,1,98692505,12255221,920508256,1000000000,3524124991488,(0xf2835209bf/0x1edcc9260000000),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem aP:Valid za0/\yes za0:=
 ub9 za0 (by decide +kernel) (ub8 za0 ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem zaT:Covers 8 6 9 10 1 (11861/1024) (187/16):=
 cover_leaf za0 aP.1 aP.2
theorem zaU:Covers 8 6 9 10 1 (5877/512) (187/16):=(join zaS zaT)
def za1:Plan:=⟨(187/16),(12079/1024),2,10,8,6,9,10,1,98465177,12368885,917041179,1000000000,3524124991488,(2076525881281/0x3d7e0e1e6000000),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem aQ:Valid za1/\yes za1:=
 ub9 za1 (by decide +kernel) (ub8 za1 ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem zaV:Covers 8 6 9 10 1 (187/16) (12079/1024):=
 cover_leaf za1 aQ.1 aQ.2
def za2:Plan:=⟨(12079/1024),(6095/512),2,10,8,6,9,10,1,98237849,12482549,917041179,1000000000,3524124991488,(2074498939585/0x3d7e0e1e6000000),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem aR:Valid za2/\yes za2:=
 ub9 za2 (by decide +kernel) (ub8 za2 ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem zaW:Covers 8 6 9 10 1 (12079/1024) (6095/512):=
 cover_leaf za2 aR.1 aR.2
theorem zaX:Covers 8 6 9 10 1 (187/16) (6095/512):=(join zaV zaW)
def za3:Plan:=⟨(6095/512),(769/64),2,10,8,6,9,10,1,98004379,12599284,913600121,1000000000,3524124991488,(8289668934055/0xf50bf1208000000),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem aS:Valid za3/\yes za3:=
 ub9 za3 (by decide +kernel) (ub8 za3 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem zaY:Covers 8 6 9 10 1 (6095/512) (769/64):=
 cover_leaf za3 aS.1 aS.2
def za4:Plan:=⟨(769/64),(6209/512),2,10,8,6,9,10,1,97770907,12716020,913600121,1000000000,3524124991488,(8281342038439/0xf50bf1208000000),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem aT:Valid za4/\yes za4:=
 ub9 za4 (by decide +kernel) (ub8 za4 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem zaZ:Covers 8 6 9 10 1 (769/64) (6209/512):=
 cover_leaf za4 aT.1 aT.2
theorem zb0:Covers 8 6 9 10 1 (6095/512) (6209/512):=(join zaY zaZ)
def za5:Plan:=⟨(6209/512),(12533/1024),2,10,8,6,9,10,1,97535387,12833780,913600121,1000000000,3524124991488,(8272942099879/0xf50bf1208000000),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem aU:Valid za5/\yes za5:=
 ub9 za5 (by decide +kernel) (ub8 za5 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem zb1:Covers 8 6 9 10 1 (6209/512) (12533/1024):=
 cover_leaf za5 aU.1 aU.2
def za6:Plan:=⟨(12533/1024),(1581/128),2,10,8,6,9,10,1,97299867,12951540,910184790,1000000000,3524124991488,(687228240131/91622200930467840),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem aV:Valid za6/\yes za6:=
 ub9 za6 (by decide +kernel) (ub8 za6 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem zb2:Covers 8 6 9 10 1 (12533/1024) (1581/128):=
 cover_leaf za6 aV.1 aV.2
theorem zb3:Covers 8 6 9 10 1 (6209/512) (1581/128):=(join zb1 zb2)
def za7:Plan:=⟨(1581/128),(12763/1024),2,10,8,6,9,10,1,97064347,13069300,910184790,1000000000,3524124991488,(228847664897/0x6c80a2ac000000),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem aW:Valid za7/\yes za7:=
 ub9 za7 (by decide +kernel) (ub8 za7 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem zb4:Covers 8 6 9 10 1 (1581/128) (12763/1024):=
 cover_leaf za7 aW.1 aW.2
def za8:Plan:=⟨(12763/1024),(6439/512),2,10,8,6,9,10,1,96828827,13187060,906794900,1000000000,3524124991488,(685857749251/91280963429990400),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem aX:Valid za8/\yes za8:=
 ub9 za8 (by decide +kernel) (ub8 za8 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem zb5:Covers 8 6 9 10 1 (12763/1024) (6439/512):=
 cover_leaf za8 aX.1 aX.2
theorem zb6:Covers 8 6 9 10 1 (1581/128) (6439/512):=(join zb4 zb5)
def za9:Plan:=⟨(6439/512),(13001/1024),1,8,8,6,9,10,1,77826461,13313012,1042717165,1000000000,2292999998848,(2048691209497/0x8bd6da554000000),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem aY:Valid za9/\yes za9:=
 ub9 za9 (by decide +kernel) (ub8 za9 ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem zb7:Covers 8 6 9 10 1 (6439/512) (13001/1024):=
 cover_leaf za9 aY.1 aY.2
def zaa:Plan:=⟨(13001/1024),(3281/256),1,8,8,6,9,10,1,77700509,13438964,1042717165,1000000000,2292999998848,(409455832325/0x1bf7c5444000000),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem aZ:Valid zaa/\yes zaa:=
 ub9 zaa (by decide +kernel) (ub8 zaa ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem zb8:Covers 8 6 9 10 1 (13001/1024) (3281/256):=
 cover_leaf zaa aZ.1 aZ.2
theorem zb9:Covers 8 6 9 10 1 (6439/512) (3281/256):=(join zb7 zb8)
def zab:Plan:=⟨(3281/256),(74448821/4194300),0,6,8,6,9,10,1,70891199,18612206,934642752,1000000000,1765874998656,(90366880073/0x948eb600000000),⟨0,0,0,0,0,129665799,0,12966580⟩⟩
private theorem a_:Valid zab/\yes zab:=
 ub9 zab (by decide +kernel) (ub8 zab ⟨0,0,129665799,0,0⟩ ⟨0,0,129665799,0,0⟩ (by decide +kernel))
theorem zba:Covers 8 6 9 10 1 (3281/256) (74448821/4194300):=
 cover_leaf zab a_.1 a_.2
theorem KaX:Covers 8 6 9 10 1 (527/50) (74448821/4194300):=(join (join (join zaF (join zaI zaL)) (join zaO (join zaR zaU))) (join (join zaX (join zb0 zb3)) (join zb6 (join zb9 zba))))
