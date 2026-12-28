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
def uALH:Plan:=⟨(10485748/1048575),(5426375113/536870400),2,6,8,4,7,10,0,78381049,10598389,1140608659,1000000000,2253000000000,(2441984234509/688904562366480384),⟨60763889,8680556,8680556,0,342287699,0,342287699,0⟩⟩
private theorem uBJa : Valid uALH /\ Priced uALH :=
  ub9 uALH (by decide +kernel) (ub8 uALH ⟨0,0,0,342287699,342287699⟩ ⟨8680556,0,0,342287699,342287699⟩ (by decide +kernel))
theorem uDUm:Covers 8 4 7 10 0 (10485748/1048575) (5426375113/536870400):=
  cover_leaf uALH uBJa.1 uBJa.2
def uALI:Plan:=⟨(5426375113/536870400),(2615/256),2,10,8,4,7,10,0,101787447,10711030,942049954,1000000000,3523857142272,(708815051837/94829853366288384),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJb : Valid uALI /\ Priced uALI :=
  ub9 uALI (by decide +kernel) (ub8 uALI ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUn:Covers 8 4 7 10 0 (5426375113/536870400) (2615/256):=
  cover_leaf uALI uBJb.1 uBJb.2
theorem uDUl:Covers 8 4 7 10 0 (10485748/1048575) (2615/256):= (join uDUm uDUn)
def uALJ:Plan:=⟨(2615/256),(2639/256),2,10,8,4,7,10,0,101590839,10809334,938419701,1000000000,3523857142272,(33119667895/4428019693780992),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJc : Valid uALJ /\ Priced uALJ :=
  ub9 uALJ (by decide +kernel) (ub8 uALJ ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUp:Covers 8 4 7 10 0 (2615/256) (2639/256):=
  cover_leaf uALJ uBJc.1 uBJc.2
def uALK:Plan:=⟨(2639/256),(2663/256),2,10,8,4,7,10,0,101394231,10907638,938419701,1000000000,3523857142272,(33090434743/4428019693780992),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJd : Valid uALK /\ Priced uALK :=
  ub9 uALK (by decide +kernel) (ub8 uALK ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUq:Covers 8 4 7 10 0 (2639/256) (2663/256):=
  cover_leaf uALK uBJd.1 uBJd.2
theorem uDUo:Covers 8 4 7 10 0 (2615/256) (2663/256):= (join uDUp uDUq)
def uALL:Plan:=⟨(2663/256),(2687/256),2,10,8,4,7,10,0,101197623,11005942,938419701,1000000000,3523857142272,(33061201591/4428019693780992),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJe : Valid uALL /\ Priced uALL :=
  ub9 uALL (by decide +kernel) (ub8 uALL ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUs:Covers 8 4 7 10 0 (2663/256) (2687/256):=
  cover_leaf uALL uBJe.1 uBJe.2
def uALM:Plan:=⟨(2687/256),(2711/256),2,10,8,4,7,10,0,101001015,11104246,934817319,1000000000,3523857142272,(33031968439/4411021522894848),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJf : Valid uALM /\ Priced uALM :=
  ub9 uALM (by decide +kernel) (ub8 uALM ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUt:Covers 8 4 7 10 0 (2687/256) (2711/256):=
  cover_leaf uALM uBJf.1 uBJf.2
theorem uDUr:Covers 8 4 7 10 0 (2663/256) (2711/256):= (join uDUs uDUt)
def uALN:Plan:=⟨(2711/256),(5469/512),2,10,8,4,7,10,0,100808503,11200502,934817319,1000000000,3523857142272,(33003344311/4411021522894848),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJg : Valid uALN /\ Priced uALN :=
  ub9 uALN (by decide +kernel) (ub8 uALN ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUv:Covers 8 4 7 10 0 (2711/256) (5469/512):=
  cover_leaf uALN uBJg.1 uBJg.2
def uALO:Plan:=⟨(5469/512),(1379/128),2,10,8,4,7,10,0,100615991,11296758,931242489,1000000000,3523857142272,(1052797554667/140612907476975616),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJh : Valid uALO /\ Priced uALO :=
  ub9 uALO (by decide +kernel) (ub8 uALO ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUw:Covers 8 4 7 10 0 (5469/512) (1379/128):=
  cover_leaf uALO uBJh.1 uBJh.2
theorem uDUu:Covers 8 4 7 10 0 (2711/256) (1379/128):= (join uDUv uDUw)
def uALP:Plan:=⟨(1379/128),(11125/1024),2,10,8,4,7,10,0,100425527,11391990,931242489,1000000000,3523857142272,(1051910944747/140612907476975616),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJi : Valid uALP /\ Priced uALP :=
  ub9 uALP (by decide +kernel) (ub8 uALP ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUy:Covers 8 4 7 10 0 (1379/128) (11125/1024):=
  cover_leaf uALP uBJi.1 uBJi.2
def uALQ:Plan:=⟨(11125/1024),(5609/512),2,10,8,4,7,10,0,100235063,11487222,931242489,1000000000,3523857142272,(1051024334827/140612907476975616),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJj : Valid uALQ /\ Priced uALQ :=
  ub9 uALQ (by decide +kernel) (ub8 uALQ ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUz:Covers 8 4 7 10 0 (11125/1024) (5609/512):=
  cover_leaf uALQ uBJj.1 uBJj.2
theorem uDUx:Covers 8 4 7 10 0 (1379/128) (5609/512):= (join uDUy uDUz)
def uALR:Plan:=⟨(5609/512),(11313/1024),2,10,8,4,7,10,0,100040505,11584501,927694895,1000000000,3520682537280,(350039555779/46692412906536960),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJk : Valid uALR /\ Priced uALR :=
  ub9 uALR (by decide +kernel) (ub8 uALR ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU1:Covers 8 4 7 10 0 (5609/512) (11313/1024):=
  cover_leaf uALR uBJk.1 uBJk.2
def uALS:Plan:=⟨(11313/1024),(713/64),2,10,8,4,7,10,0,99845945,11681781,927694895,1000000000,3520682537280,(1049212990537/140077238719610880),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJl : Valid uALS /\ Priced uALS :=
  ub9 uALS (by decide +kernel) (ub8 uALS ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU2:Covers 8 4 7 10 0 (11313/1024) (713/64):=
  cover_leaf uALS uBJl.1 uBJl.2
theorem uDU0:Covers 8 4 7 10 0 (5609/512) (713/64):= (join uDU1 uDU2)
def uALT:Plan:=⟨(713/64),(11509/1024),2,10,8,4,7,10,0,99639097,11785205,927694895,1000000000,3520682537280,(1048250113097/140077238719610880),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJm : Valid uALT /\ Priced uALT :=
  ub9 uALT (by decide +kernel) (ub8 uALT ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU4:Covers 8 4 7 10 0 (713/64) (11509/1024):=
  cover_leaf uALT uBJm.1 uBJm.2
def uALU:Plan:=⟨(11509/1024),(5805/512),2,10,8,4,7,10,0,99432249,11888629,924174229,1000000000,3520682537280,(116106418919/15505070661566464),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJn : Valid uALU /\ Priced uALU :=
  ub9 uALU (by decide +kernel) (ub8 uALU ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU5:Covers 8 4 7 10 0 (11509/1024) (5805/512):=
  cover_leaf uALU uBJn.1 uBJn.2
theorem uDU3:Covers 8 4 7 10 0 (713/64) (5805/512):= (join uDU4 uDU5)
def uALV:Plan:=⟨(5805/512),(2929/256),2,10,8,4,7,10,0,99215161,11997173,924174229,1000000000,3520682537280,(1043968066079/139545635954098176),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJo : Valid uALV /\ Priced uALV :=
  ub9 uALV (by decide +kernel) (ub8 uALV ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU7:Covers 8 4 7 10 0 (5805/512) (2929/256):=
  cover_leaf uALV uBJo.1 uBJo.2
def uALW:Plan:=⟨(2929/256),(5911/512),2,10,8,4,7,10,0,98998073,12105717,920680183,1000000000,3520682537280,(1042978361887/139018052673994752),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJp : Valid uALW /\ Priced uALW :=
  ub9 uALW (by decide +kernel) (ub8 uALW ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU8:Covers 8 4 7 10 0 (2929/256) (5911/512):=
  cover_leaf uALW uBJp.1 uBJp.2
theorem uDU6:Covers 8 4 7 10 0 (5805/512) (5911/512):= (join uDU7 uDU8)
def uALX:Plan:=⟨(5911/512),(1979/100),0,6,8,4,7,10,0,70895039,20751300,880722962,1000000000,1701857140672,(271108444379/118208634957070336),⟨0,0,0,0,0,148189485,0,14818949⟩⟩
private theorem uBJq : Valid uALX /\ Priced uALX :=
  ub9 uALX (by decide +kernel) (ub8 uALX ⟨0,0,148189485,0,0⟩ ⟨0,0,148189485,0,0⟩ (by decide +kernel))
theorem uDU9:Covers 8 4 7 10 0 (5911/512) (1979/100):=
  cover_leaf uALX uBJq.1 uBJq.2
theorem uBio:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):= (join (join (join uDUl uDUo) (join uDUr uDUu)) (join (join uDUx uDU0) (join uDU3 (join uDU6 uDU9))))
def uALY:Plan:=⟨(527/50),(136081/12800),2,10,8,6,9,10,1,100914017,11147745,934817319,1000000000,3524124993472,(264152263391/35288172183158784),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem uBJr : Valid uALY /\ Priced uALY :=
  ub9 uALY (by decide +kernel) (ub8 uALY ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem uDVB:Covers 8 6 9 10 1 (527/50) (136081/12800):=
  cover_leaf uALY uBJr.1 uBJr.2
def uALZ:Plan:=⟨(136081/12800),(2745/256),2,10,8,6,9,10,1,100722487,11243510,934817319,1000000000,3524124993472,(32990554807/4411021522894848),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem uBJs : Valid uALZ /\ Priced uALZ :=
  ub9 uALZ (by decide +kernel) (ub8 uALZ ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem uDVC:Covers 8 6 9 10 1 (136081/12800) (2745/256):=
  cover_leaf uALZ uBJs.1 uBJs.2
theorem uDVA:Covers 8 6 9 10 1 (527/50) (2745/256):= (join uDVB uDVC)
def uALd:Plan:=⟨(2745/256),(11073/1024),2,10,8,6,9,10,1,100532023,11338742,931242489,1000000000,3524124993472,(1052406683627/140612907476975616),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem uBJw : Valid uALd /\ Priced uALd :=
  ub9 uALd (by decide +kernel) (ub8 uALd ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem uDVI:Covers 8 6 9 10 1 (2745/256) (11073/1024):=
  cover_leaf uALd uBJw.1 uBJw.2
def uALe:Plan:=⟨(11073/1024),(5583/512),2,10,8,6,9,10,1,100341559,11433974,931242489,1000000000,3524124993472,(1051520073707/140612907476975616),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem uBJx : Valid uALe /\ Priced uALe :=
  ub9 uALe (by decide +kernel) (ub8 uALe ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem uDVJ:Covers 8 6 9 10 1 (11073/1024) (5583/512):=
  cover_leaf uALe uBJx.1 uBJx.2
theorem uDVH:Covers 8 6 9 10 1 (2745/256) (5583/512):= (join uDVI uDVJ)
def uALf:Plan:=⟨(5583/512),(11259/1024),2,10,8,6,9,10,1,100151095,11529206,931242489,1000000000,3521694439680,(1050633463787/140612907476975616),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem uBJy : Valid uALf /\ Priced uALf :=
  ub9 uALf (by decide +kernel) (ub8 uALf ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem uDVL:Covers 8 6 9 10 1 (5583/512) (11259/1024):=
  cover_leaf uALf uBJy.1 uBJy.2
def uALg:Plan:=⟨(11259/1024),(1419/128),2,10,8,6,9,10,1,99960633,11624437,927694895,1000000000,3521694439680,(116638540353/15564137635512320),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem uBJz : Valid uALg /\ Priced uALg :=
  ub9 uALg (by decide +kernel) (ub8 uALg ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem uDVM:Covers 8 6 9 10 1 (11259/1024) (1419/128):=
  cover_leaf uALg uBJz.1 uBJz.2
theorem uDVK:Covers 8 6 9 10 1 (5583/512) (1419/128):= (join uDVL uDVM)
def uALh:Plan:=⟨(1419/128),(5725/512),2,10,8,6,9,10,1,99759929,11724789,927694895,1000000000,3524124991488,(1048812586057/140077238719610880),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ0 : Valid uALh /\ Priced uALh :=
  ub9 uALh (by decide +kernel) (ub8 uALh ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVO:Covers 8 6 9 10 1 (1419/128) (5725/512):=
  cover_leaf uALh uBJ0.1 uBJ0.2
def uALi:Plan:=⟨(5725/512),(2887/256),2,10,8,6,9,10,1,99559225,11825141,924174229,1000000000,3524124991488,(1045536653855/139545635954098176),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ1 : Valid uALi /\ Priced uALi :=
  ub9 uALi (by decide +kernel) (ub8 uALi ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVP:Covers 8 6 9 10 1 (5725/512) (2887/256):=
  cover_leaf uALi uBJ1.1 uBJ1.2
theorem uDVN:Covers 8 6 9 10 1 (1419/128) (2887/256):= (join uDVO uDVP)
def uALj:Plan:=⟨(2887/256),(11651/1024),2,10,8,6,9,10,1,99348281,11930613,924174229,1000000000,3521694439680,(1044574960159/139545635954098176),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem uBJ2 : Valid uALj /\ Priced uALj :=
  ub9 uALj (by decide +kernel) (ub8 uALj ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem uDVR:Covers 8 6 9 10 1 (2887/256) (11651/1024):=
  cover_leaf uALj uBJ2.1 uBJ2.2
def uALk:Plan:=⟨(11651/1024),(5877/512),2,10,8,6,9,10,1,99137337,12036085,924174229,1000000000,3521694439680,(115957029607/15505070661566464),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem uBJ3 : Valid uALk /\ Priced uALk :=
  ub9 uALk (by decide +kernel) (ub8 uALk ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem uDVS:Covers 8 6 9 10 1 (11651/1024) (5877/512):=
  cover_leaf uALk uBJ3.1 uBJ3.2
theorem uDVQ:Covers 8 6 9 10 1 (2887/256) (5877/512):= (join uDVR uDVS)
def uALl:Plan:=⟨(5877/512),(11861/1024),2,10,8,6,9,10,1,98918201,12145653,920680183,1000000000,3524124991488,(1042614225439/139018052673994752),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ4 : Valid uALl /\ Priced uALl :=
  ub9 uALl (by decide +kernel) (ub8 uALl ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVU:Covers 8 6 9 10 1 (5877/512) (11861/1024):=
  cover_leaf uALl uBJ4.1 uBJ4.2
def uALm:Plan:=⟨(11861/1024),(187/16),2,10,8,6,9,10,1,98699065,12255221,920680183,1000000000,3524124991488,(1041615184415/139018052673994752),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ5 : Valid uALm /\ Priced uALm :=
  ub9 uALm (by decide +kernel) (ub8 uALm ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVV:Covers 8 6 9 10 1 (11861/1024) (187/16):=
  cover_leaf uALm uBJ5.1 uBJ5.2
theorem uDVT:Covers 8 6 9 10 1 (5877/512) (187/16):= (join uDVU uDVV)
def uALn:Plan:=⟨(187/16),(12079/1024),2,10,8,6,9,10,1,98471737,12368885,917212458,1000000000,3524124991488,(2076584372701/276988887463624704),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ6 : Valid uALn /\ Priced uALn :=
  ub9 uALn (by decide +kernel) (ub8 uALn ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVX:Covers 8 6 9 10 1 (187/16) (12079/1024):=
  cover_leaf uALn uBJ6.1 uBJ6.2
def uALo:Plan:=⟨(12079/1024),(6095/512),2,10,8,6,9,10,1,98244409,12482549,917212458,1000000000,3524124991488,(2074557431005/276988887463624704),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ7 : Valid uALo /\ Priced uALo :=
  ub9 uALo (by decide +kernel) (ub8 uALo ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVY:Covers 8 6 9 10 1 (12079/1024) (6095/512):=
  cover_leaf uALo uBJ7.1 uBJ7.2
theorem uDVW:Covers 8 6 9 10 1 (187/16) (6095/512):= (join uDVX uDVY)
def uALp:Plan:=⟨(6095/512),(769/64),2,10,8,6,9,10,1,98010939,12599284,913770758,1000000000,3524124991488,(8289902899735/1103798115464380416),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBJ8 : Valid uALp /\ Priced uALp :=
  ub9 uALp (by decide +kernel) (ub8 uALp ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVa:Covers 8 6 9 10 1 (6095/512) (769/64):=
  cover_leaf uALp uBJ8.1 uBJ8.2
def uALq:Plan:=⟨(769/64),(6209/512),2,10,8,6,9,10,1,97777467,12716020,913770758,1000000000,3524124991488,(8281576004119/1103798115464380416),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBJ9 : Valid uALq /\ Priced uALq :=
  ub9 uALq (by decide +kernel) (ub8 uALq ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVb:Covers 8 6 9 10 1 (769/64) (6209/512):=
  cover_leaf uALq uBJ9.1 uBJ9.2
theorem uDVZ:Covers 8 6 9 10 1 (6095/512) (6209/512):= (join uDVa uDVb)
def uALr:Plan:=⟨(6209/512),(12533/1024),2,10,8,6,9,10,1,97541947,12833780,913770758,1000000000,3524124991488,(8273176065559/1103798115464380416),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBKA : Valid uALr /\ Priced uALr :=
  ub9 uALr (by decide +kernel) (ub8 uALr ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVd:Covers 8 6 9 10 1 (6209/512) (12533/1024):=
  cover_leaf uALr uBKA.1 uBKA.2
def uALs:Plan:=⟨(12533/1024),(1581/128),2,10,8,6,9,10,1,97306427,12951540,910354789,1000000000,3524124991488,(687247326451/91639313590124544),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBKB : Valid uALs /\ Priced uALs :=
  ub9 uALs (by decide +kernel) (ub8 uALs ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVe:Covers 8 6 9 10 1 (12533/1024) (1581/128):=
  cover_leaf uALs uBKB.1 uBKB.2
theorem uDVc:Covers 8 6 9 10 1 (6209/512) (1581/128):= (join uDVd uDVe)
def uALt:Plan:=⟨(1581/128),(12763/1024),2,10,8,6,9,10,1,97070907,13069300,910354789,1000000000,3524124991488,(686562081011/91639313590124544),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBKC : Valid uALt /\ Priced uALt :=
  ub9 uALt (by decide +kernel) (ub8 uALt ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVg:Covers 8 6 9 10 1 (1581/128) (12763/1024):=
  cover_leaf uALt uBKC.1 uBKC.2
def uALu:Plan:=⟨(12763/1024),(6439/512),2,10,8,6,9,10,1,96835387,13187060,906964266,1000000000,3524124991488,(228625611857/30432670789926912),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBKD : Valid uALu /\ Priced uALu :=
  ub9 uALu (by decide +kernel) (ub8 uALu ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVh:Covers 8 6 9 10 1 (12763/1024) (6439/512):=
  cover_leaf uALu uBKD.1 uBKD.2
theorem uDVf:Covers 8 6 9 10 1 (1581/128) (6439/512):= (join uDVg uDVh)
def uALa:Plan:=⟨(6439/512),(13001/1024),1,8,8,6,9,10,1,77831341,13313012,1042911918,1000000000,2292999998848,(2048745919177/629897706621370368),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem uBJt : Valid uALa /\ Priced uALa :=
  ub9 uALa (by decide +kernel) (ub8 uALa ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem uDVE:Covers 8 6 9 10 1 (6439/512) (13001/1024):=
  cover_leaf uALa uBJt.1 uBJt.2
def uALb:Plan:=⟨(13001/1024),(3281/256),1,8,8,6,9,10,1,77705389,13438964,1042911918,1000000000,2292999998848,(2047333871305/629897706621370368),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem uBJu : Valid uALb /\ Priced uALb :=
  ub9 uALb (by decide +kernel) (ub8 uALb ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem uDVF:Covers 8 6 9 10 1 (13001/1024) (3281/256):=
  cover_leaf uALb uBJu.1 uBJu.2
theorem uDVD:Covers 8 6 9 10 1 (6439/512) (3281/256):= (join uDVE uDVF)
def uALc:Plan:=⟨(3281/256),(74448821/4194300),0,6,8,6,9,10,1,70895039,18612206,934817319,1000000000,1765874998656,(271108444379/125469056651231232),⟨0,0,0,0,0,129665799,0,12966580⟩⟩
private theorem uBJv : Valid uALc /\ Priced uALc :=
  ub9 uALc (by decide +kernel) (ub8 uALc ⟨0,0,129665799,0,0⟩ ⟨0,0,129665799,0,0⟩ (by decide +kernel))
theorem uDVG:Covers 8 6 9 10 1 (3281/256) (74448821/4194300):=
  cover_leaf uALc uBJv.1 uBJv.2
theorem uBip:Covers 8 6 9 10 1 (527/50) (74448821/4194300):= (join (join (join uDVA (join uDVH uDVK)) (join uDVN (join uDVQ uDVT))) (join (join uDVW (join uDVZ uDVc)) (join uDVf (join uDVD uDVG))))
