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
def uAO0:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,9,10,0,102043449,10583029,942049954,1000000000,3524571428608,(2838575305247/379319413465153536),⟨300843254,42534722,43154762,0,435435482,435435482,0,62004⟩⟩
private theorem uBNJ : Valid uAO0 /\ Priced uAO0 :=
  ub9 uAO0 (by decide +kernel) (ub8 uAO0 ⟨0,0,435435482,0,434815442⟩ ⟨43154762,0,435435482,0,435435482⟩ (by decide +kernel))
theorem uDZ5:Covers 8 4 9 10 0 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAO0 uBNJ.1 uBNJ.2
def uAO1:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,9,10,0,101848887,10680310,942049954,1000000000,3524571430400,(709013956157/94829853366288384),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNK : Valid uAO1 /\ Priced uAO1 :=
  ub9 uAO1 (by decide +kernel) (ub8 uAO1 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDZ6:Covers 8 4 9 10 0 (10837021601/1073740800) (5215/512):=
  cover_leaf uAO1 uBNK.1 uBNK.2
theorem uDZ4:Covers 8 4 9 10 0 (10485748/1048575) (5215/512):= (join uDZ5 uDZ6)
def uAO2:Plan:=⟨(5215/512),(5263/512),2,10,8,4,9,10,0,101652279,10778614,938419701,1000000000,3524571430400,(33128803255/4428019693780992),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNL : Valid uAO2 /\ Priced uAO2 :=
  ub9 uAO2 (by decide +kernel) (ub8 uAO2 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDZ8:Covers 8 4 9 10 0 (5215/512) (5263/512):=
  cover_leaf uAO2 uBNL.1 uBNL.2
def uAO3:Plan:=⟨(5263/512),(5311/512),2,10,8,4,9,10,0,101455671,10876918,938419701,1000000000,3524571430400,(33099570103/4428019693780992),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNM : Valid uAO3 /\ Priced uAO3 :=
  ub9 uAO3 (by decide +kernel) (ub8 uAO3 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDZ9:Covers 8 4 9 10 0 (5263/512) (5311/512):=
  cover_leaf uAO3 uBNM.1 uBNM.2
theorem uDZ7:Covers 8 4 9 10 0 (5215/512) (5311/512):= (join uDZ8 uDZ9)
def uAO4:Plan:=⟨(5311/512),(10717/1024),2,10,8,4,9,10,0,101261111,10974198,938419701,1000000000,3524571430400,(33070641463/4428019693780992),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNN : Valid uAO4 /\ Priced uAO4 :=
  ub9 uAO4 (by decide +kernel) (ub8 uAO4 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDaB:Covers 8 4 9 10 0 (5311/512) (10717/1024):=
  cover_leaf uAO4 uBNN.1 uBNN.2
def uAO5:Plan:=⟨(10717/1024),(2703/256),2,10,8,4,9,10,0,101066551,11071478,934817319,1000000000,3524571430400,(33041712823/4411021522894848),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNO : Valid uAO5 /\ Priced uAO5 :=
  ub9 uAO5 (by decide +kernel) (ub8 uAO5 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDaC:Covers 8 4 9 10 0 (10717/1024) (2703/256):=
  cover_leaf uAO5 uBNO.1 uBNO.2
theorem uDaA:Covers 8 4 9 10 0 (5311/512) (2703/256):= (join uDaB uDaC)
def uAO6:Plan:=⟨(2703/256),(107/10),2,10,8,4,9,10,0,100770001,11219753,934817319,1000000000,3524571430400,(263980956359/35288172183158784),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNP : Valid uAO6 /\ Priced uAO6 :=
  ub9 uAO6 (by decide +kernel) (ub8 uAO6 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDaD:Covers 8 4 9 10 0 (2703/256) (107/10):=
  cover_leaf uAO6 uBNP.1 uBNP.2
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):= (join (join uDZ4 uDZ7) (join uDaA uDaD))
def uAO7:Plan:=⟨(9437173/1048575),(9742309301/1073740800),2,10,6,4,8,9,0,104181559,9513974,956856253,1000000000,3480769238208,(8640752469955/1155843650702278656),⟨120192308,0,30048077,0,0,453039653,0,3338675⟩⟩
private theorem uBNQ : Valid uAO7 /\ Priced uAO7 :=
  ub9 uAO7 (by decide +kernel) (ub8 uAO7 ⟨0,0,30048075,0,0⟩ ⟨30048075,0,0,0,0⟩ (by decide +kernel))
theorem uDaH:Covers 6 4 8 9 0 (9437173/1048575) (9742309301/1073740800):=
  cover_leaf uAO7 uBNQ.1 uBNQ.2
def uAO8:Plan:=⟨(9742309301/1073740800),(4683/512),2,10,6,4,8,9,0,104027957,9590775,956856253,1000000000,3521658249920,(8634532971373/1155843650702278656),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNR : Valid uAO8 /\ Priced uAO8 :=
  ub9 uAO8 (by decide +kernel) (ub8 uAO8 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaI:Covers 6 4 8 9 0 (9742309301/1073740800) (4683/512):=
  cover_leaf uAO8 uBNR.1 uBNR.2
theorem uDaG:Covers 6 4 8 9 0 (9437173/1048575) (4683/512):= (join uDaH uDaI)
def uAO9:Plan:=⟨(4683/512),(9443/1024),2,10,6,4,8,9,0,103870261,9669623,956856253,1000000000,3521658249920,(8628147702637/1155843650702278656),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNS : Valid uAO9 /\ Priced uAO9 :=
  ub9 uAO9 (by decide +kernel) (ub8 uAO9 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaK:Covers 6 4 8 9 0 (4683/512) (9443/1024):=
  cover_leaf uAO9 uBNS.1 uBNS.2
def uAPA:Plan:=⟨(9443/1024),(595/64),2,10,6,4,8,9,0,103712565,9748471,953111215,1000000000,3521658249920,(68265019061/9137458700615680),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNT : Valid uAPA /\ Priced uAPA :=
  ub9 uAPA (by decide +kernel) (ub8 uAPA ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaL:Covers 6 4 8 9 0 (9443/1024) (595/64):=
  cover_leaf uAPA uBNT.1 uBNT.2
theorem uDaJ:Covers 6 4 8 9 0 (4683/512) (595/64):= (join uDaK uDaL)
def uAPB:Plan:=⟨(595/64),(4801/512),2,10,6,4,8,9,0,103544629,9832439,953111215,1000000000,3521658249920,(68212119221/9137458700615680),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNU : Valid uAPB /\ Priced uAPB :=
  ub9 uAPB (by decide +kernel) (ub8 uAPB ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaN:Covers 6 4 8 9 0 (595/64) (4801/512):=
  cover_leaf uAPB uBNU.1 uBNU.2
def uAPC:Plan:=⟨(4801/512),(2421/256),2,10,6,4,8,9,0,103376693,9916407,953111215,1000000000,3521658249920,(68159219381/9137458700615680),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNV : Valid uAPC /\ Priced uAPC :=
  ub9 uAPC (by decide +kernel) (ub8 uAPC ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaO:Covers 6 4 8 9 0 (4801/512) (2421/256):=
  cover_leaf uAPC uBNV.1 uBNV.2
theorem uDaM:Covers 6 4 8 9 0 (595/64) (2421/256):= (join uDaN uDaO)
def uAPD:Plan:=⟨(2421/256),(2377/250),2,10,6,4,8,9,0,103269803,9969852,949395379,1000000000,3521658249920,(1258255523/168107771428864),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNW : Valid uAPD /\ Priced uAPD :=
  ub9 uAPD (by decide +kernel) (ub8 uAPD ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaP:Covers 6 4 8 9 0 (2421/256) (2377/250):=
  cover_leaf uAPD uBNW.1 uBNW.2
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):= (join (join uDaG uDaJ) (join uDaM uDaP))
def uAPE:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,6,8,0,106311477,8449015,972135407,1000000000,3458333336896,(730896759659/97858354226921472),⟨299479167,42534722,71469907,0,0,0,427460224,3616898⟩⟩
private theorem uBNX : Valid uAPE /\ Priced uAPE :=
  ub9 uAPE (by decide +kernel) (ub8 uAPE ⟨0,0,0,28935184,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem uDaR:Covers 6 4 6 8 0 (8388598/1048575) (8651791301/1073740800):=
  cover_leaf uAPE uBNX.1 uBNX.2
def uAPF:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,6,8,0,106190643,8509432,972135407,1000000000,3458333338368,(2921888616071/391433416907685888),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNY : Valid uAPF /\ Priced uAPF :=
  ub9 uAPF (by decide +kernel) (ub8 uAPF ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaS:Covers 6 4 6 8 0 (8651791301/1073740800) (4155/512):=
  cover_leaf uAPF uBNY.1 uBNY.2
theorem uDaQ:Covers 6 4 6 8 0 (8388598/1048575) (4155/512):= (join uDaR uDaS)
def uAPG:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,6,8,0,106069811,8569848,972135407,1000000000,3458333338368,(8760570664853/1174300250723057664),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNZ : Valid uAPG /\ Priced uAPG :=
  ub9 uAPG (by decide +kernel) (ub8 uAPG ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaU:Covers 6 4 6 8 0 (4155/512) (8369/1024):=
  cover_leaf uAPG uBNZ.1 uBNZ.2
def uAPH:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,6,8,0,105948979,8630264,972135407,1000000000,3458333338368,(8755475481493/1174300250723057664),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNa : Valid uAPH /\ Priced uAPH :=
  ub9 uAPH (by decide +kernel) (ub8 uAPH ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaV:Covers 6 4 6 8 0 (8369/1024) (2107/256):=
  cover_leaf uAPH uBNa.1 uBNa.2
theorem uDaT:Covers 6 4 6 8 0 (4155/512) (2107/256):= (join uDaU uDaV)
def uAPI:Plan:=⟨(2107/256),(4245/512),2,10,6,4,6,8,0,105822003,8693752,968270054,1000000000,3458333338368,(727406690023/97469255053737984),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNb : Valid uAPI /\ Priced uAPI :=
  ub9 uAPI (by decide +kernel) (ub8 uAPI ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaX:Covers 6 4 6 8 0 (2107/256) (4245/512):=
  cover_leaf uAPI uBNb.1 uBNb.2
def uAPJ:Plan:=⟨(4245/512),(1069/128),2,10,6,4,6,8,0,105695027,8757240,968270054,1000000000,3458333338368,(2180907455669/292407765161213952),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNc : Valid uAPJ /\ Priced uAPJ :=
  ub9 uAPJ (by decide +kernel) (ub8 uAPJ ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaY:Covers 6 4 6 8 0 (4245/512) (1069/128):=
  cover_leaf uAPJ uBNc.1 uBNc.2
theorem uDaW:Covers 6 4 6 8 0 (2107/256) (1069/128):= (join uDaX uDaY)
def uAPK:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,6,8,0,105561907,8823800,968270054,1000000000,3458333338368,(128207725157/17200456774189056),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNd : Valid uAPK /\ Priced uAPK :=
  ub9 uAPK (by decide +kernel) (ub8 uAPK ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaa:Covers 6 4 6 8 0 (1069/128) (8617/1024):=
  cover_leaf uAPK uBNd.1 uBNd.2
def uAPL:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,6,8,0,105428787,8890360,968270054,1000000000,3458333338368,(726051733223/97469255053737984),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNe : Valid uAPL /\ Priced uAPL :=
  ub9 uAPL (by decide +kernel) (ub8 uAPL ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDab:Covers 6 4 6 8 0 (8617/1024) (4341/512):=
  cover_leaf uAPL uBNe.1 uBNe.2
theorem uDaZ:Covers 6 4 6 8 0 (1069/128) (4341/512):= (join uDaa uDab)
def uAPM:Plan:=⟨(4341/512),(17/2),2,10,6,4,6,8,0,105383731,8912888,964435318,1000000000,3458333338368,(311098490467/41607101952294912),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNf : Valid uAPM /\ Priced uAPM :=
  ub9 uAPM (by decide +kernel) (ub8 uAPM ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDac:Covers 6 4 6 8 0 (4341/512) (17/2):=
  cover_leaf uAPM uBNf.1 uBNf.2
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):= (join (join uDaQ uDaT) (join uDaW (join uDaZ uDac)))
def uAPN:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,7,8,0,106311477,8449015,972135407,1000000000,3458333336896,(730896759659/97858354226921472),⟨299479167,42534722,71469907,0,0,427460224,0,3616898⟩⟩
private theorem uBNg : Valid uAPN /\ Priced uAPN :=
  ub9 uAPN (by decide +kernel) (ub8 uAPN ⟨0,0,28935184,0,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem uDae:Covers 6 4 7 8 0 (8388598/1048575) (8651791301/1073740800):=
  cover_leaf uAPN uBNg.1 uBNg.2
def uAPO:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,7,8,0,106190643,8509432,972135407,1000000000,3458333338368,(2921888616071/391433416907685888),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNh : Valid uAPO /\ Priced uAPO :=
  ub9 uAPO (by decide +kernel) (ub8 uAPO ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaf:Covers 6 4 7 8 0 (8651791301/1073740800) (4155/512):=
  cover_leaf uAPO uBNh.1 uBNh.2
theorem uDad:Covers 6 4 7 8 0 (8388598/1048575) (4155/512):= (join uDae uDaf)
def uAPP:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,7,8,0,106069811,8569848,972135407,1000000000,3458333338368,(8760570664853/1174300250723057664),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNi : Valid uAPP /\ Priced uAPP :=
  ub9 uAPP (by decide +kernel) (ub8 uAPP ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDah:Covers 6 4 7 8 0 (4155/512) (8369/1024):=
  cover_leaf uAPP uBNi.1 uBNi.2
def uAPQ:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,7,8,0,105948979,8630264,972135407,1000000000,3458333338368,(8755475481493/1174300250723057664),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNj : Valid uAPQ /\ Priced uAPQ :=
  ub9 uAPQ (by decide +kernel) (ub8 uAPQ ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDai:Covers 6 4 7 8 0 (8369/1024) (2107/256):=
  cover_leaf uAPQ uBNj.1 uBNj.2
theorem uDag:Covers 6 4 7 8 0 (4155/512) (2107/256):= (join uDah uDai)
def uAPR:Plan:=⟨(2107/256),(4245/512),2,10,6,4,7,8,0,105822003,8693752,968270054,1000000000,3458333338368,(727406690023/97469255053737984),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNk : Valid uAPR /\ Priced uAPR :=
  ub9 uAPR (by decide +kernel) (ub8 uAPR ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDak:Covers 6 4 7 8 0 (2107/256) (4245/512):=
  cover_leaf uAPR uBNk.1 uBNk.2
def uAPS:Plan:=⟨(4245/512),(1069/128),2,10,6,4,7,8,0,105695027,8757240,968270054,1000000000,3458333338368,(2180907455669/292407765161213952),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNl : Valid uAPS /\ Priced uAPS :=
  ub9 uAPS (by decide +kernel) (ub8 uAPS ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDal:Covers 6 4 7 8 0 (4245/512) (1069/128):=
  cover_leaf uAPS uBNl.1 uBNl.2
theorem uDaj:Covers 6 4 7 8 0 (2107/256) (1069/128):= (join uDak uDal)
def uAPT:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,7,8,0,105561907,8823800,968270054,1000000000,3458333338368,(128207725157/17200456774189056),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNm : Valid uAPT /\ Priced uAPT :=
  ub9 uAPT (by decide +kernel) (ub8 uAPT ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDan:Covers 6 4 7 8 0 (1069/128) (8617/1024):=
  cover_leaf uAPT uBNm.1 uBNm.2
def uAPU:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,7,8,0,105428787,8890360,968270054,1000000000,3458333338368,(726051733223/97469255053737984),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNn : Valid uAPU /\ Priced uAPU :=
  ub9 uAPU (by decide +kernel) (ub8 uAPU ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDao:Covers 6 4 7 8 0 (8617/1024) (4341/512):=
  cover_leaf uAPU uBNn.1 uBNn.2
theorem uDam:Covers 6 4 7 8 0 (1069/128) (4341/512):= (join uDan uDao)
def uAPV:Plan:=⟨(4341/512),(17/2),2,10,6,4,7,8,0,105383731,8912888,964435318,1000000000,3458333338368,(311098490467/41607101952294912),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNo : Valid uAPV /\ Priced uAPV :=
  ub9 uAPV (by decide +kernel) (ub8 uAPV ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDap:Covers 6 4 7 8 0 (4341/512) (17/2):=
  cover_leaf uAPV uBNo.1 uBNo.2
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):= (join (join uDad uDag) (join uDaj (join uDam uDap)))
def uAPW:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,10,12,0,97797949,12705779,913770758,1000000000,3526000000000,(4141153252445/551899057732190208),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNp : Valid uAPW /\ Priced uAPW :=
  ub9 uAPW (by decide +kernel) (ub8 uAPW ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDar:Covers 10 6 10 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAPW uBNp.1 uBNp.2
def uAPX:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,10,12,0,97552187,12828660,913770758,1000000000,3526000000000,(8273541280279/1103798115464380416),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNq : Valid uAPX /\ Priced uAPX :=
  ub9 uAPX (by decide +kernel) (ub8 uAPX ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDas:Covers 10 6 10 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAPX uBNq.1 uBNq.2
theorem uDaq:Covers 10 6 10 12 0 (12582898/1048575) (783/64):= (join uDar uDas)
def uAPY:Plan:=⟨(783/64),(12649/1024),2,10,10,6,10,12,0,97304379,12952564,910354789,1000000000,3526000000000,(687241367795/91639313590124544),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNr : Valid uAPY /\ Priced uAPY :=
  ub9 uAPY (by decide +kernel) (ub8 uAPY ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDau:Covers 10 6 10 12 0 (783/64) (12649/1024):=
  cover_leaf uAPY uBNr.1 uBNr.2
def uAPZ:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,10,12,0,97056571,13076468,910354789,1000000000,3526000000000,(228840123473/30546437863374848),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNs : Valid uAPZ /\ Priced uAPZ :=
  ub9 uAPZ (by decide +kernel) (ub8 uAPZ ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDav:Covers 10 6 10 12 0 (12649/1024) (6385/512):=
  cover_leaf uAPZ uBNs.1 uBNs.2
theorem uDat:Covers 10 6 10 12 0 (783/64) (6385/512):= (join uDau uDav)
def uAPa:Plan:=⟨(6385/512),(25/2),2,10,10,6,10,12,0,96995131,13107188,906964266,1000000000,3526000000000,(76260178971/10144223596642304),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNt : Valid uAPa /\ Priced uAPa :=
  ub9 uAPa (by decide +kernel) (ub8 uAPa ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDaw:Covers 10 6 10 12 0 (6385/512) (25/2):=
  cover_leaf uAPa uBNt.1 uBNt.2
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):= (join uDaq (join uDat uDaw))
def uAIJ:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,11,12,0,97797949,12705779,913770758,1000000000,3526000000000,(4141153252445/551899057732190208),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGc : Valid uAIJ /\ Priced uAIJ :=
  ub9 uAIJ (by decide +kernel) (ub8 uAIJ ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQZ:Covers 10 6 11 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAIJ uBGc.1 uBGc.2
def uAIK:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,11,12,0,97552187,12828660,913770758,1000000000,3526000000000,(8273541280279/1103798115464380416),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGd : Valid uAIK /\ Priced uAIK :=
  ub9 uAIK (by decide +kernel) (ub8 uAIK ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQa:Covers 10 6 11 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAIK uBGd.1 uBGd.2
theorem uDQY:Covers 10 6 11 12 0 (12582898/1048575) (783/64):= (join uDQZ uDQa)
def uAIL:Plan:=⟨(783/64),(12649/1024),2,10,10,6,11,12,0,97304379,12952564,910354789,1000000000,3526000000000,(687241367795/91639313590124544),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGe : Valid uAIL /\ Priced uAIL :=
  ub9 uAIL (by decide +kernel) (ub8 uAIL ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQc:Covers 10 6 11 12 0 (783/64) (12649/1024):=
  cover_leaf uAIL uBGe.1 uBGe.2
def uAIM:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,11,12,0,97056571,13076468,910354789,1000000000,3526000000000,(228840123473/30546437863374848),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGf : Valid uAIM /\ Priced uAIM :=
  ub9 uAIM (by decide +kernel) (ub8 uAIM ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQd:Covers 10 6 11 12 0 (12649/1024) (6385/512):=
  cover_leaf uAIM uBGf.1 uBGf.2
theorem uDQb:Covers 10 6 11 12 0 (783/64) (6385/512):= (join uDQc uDQd)
def uAIN:Plan:=⟨(6385/512),(25/2),2,10,10,6,11,12,0,96995131,13107188,906964266,1000000000,3526000000000,(76260178971/10144223596642304),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGg : Valid uAIN /\ Priced uAIN :=
  ub9 uAIN (by decide +kernel) (ub8 uAIN ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQe:Covers 10 6 11 12 0 (6385/512) (25/2):=
  cover_leaf uAIN uBGg.1 uBGg.2
theorem uBiK:Covers 10 6 11 12 0 (12582898/1048575) (25/2):= (join uDQY (join uDQb uDQe))
def uAIO:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,8,10,12,1,97797949,12705779,913770758,1000000000,3526000000000,(4141153252445/551899057732190208),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGh : Valid uAIO /\ Priced uAIO :=
  ub9 uAIO (by decide +kernel) (ub8 uAIO ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQg:Covers 10 8 10 12 1 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAIO uBGh.1 uBGh.2
def uAIP:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,8,10,12,1,97552187,12828660,913770758,1000000000,3526000000000,(8273541280279/1103798115464380416),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGi : Valid uAIP /\ Priced uAIP :=
  ub9 uAIP (by decide +kernel) (ub8 uAIP ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQh:Covers 10 8 10 12 1 (1626339697/134217600) (783/64):=
  cover_leaf uAIP uBGi.1 uBGi.2
theorem uDQf:Covers 10 8 10 12 1 (12582898/1048575) (783/64):= (join uDQg uDQh)
def uAIQ:Plan:=⟨(783/64),(12649/1024),2,10,10,8,10,12,1,97304379,12952564,910354789,1000000000,3526000000000,(687241367795/91639313590124544),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGj : Valid uAIQ /\ Priced uAIQ :=
  ub9 uAIQ (by decide +kernel) (ub8 uAIQ ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQj:Covers 10 8 10 12 1 (783/64) (12649/1024):=
  cover_leaf uAIQ uBGj.1 uBGj.2
def uAIR:Plan:=⟨(12649/1024),(6385/512),2,10,10,8,10,12,1,97056571,13076468,910354789,1000000000,3526000000000,(228840123473/30546437863374848),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGk : Valid uAIR /\ Priced uAIR :=
  ub9 uAIR (by decide +kernel) (ub8 uAIR ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQk:Covers 10 8 10 12 1 (12649/1024) (6385/512):=
  cover_leaf uAIR uBGk.1 uBGk.2
theorem uDQi:Covers 10 8 10 12 1 (783/64) (6385/512):= (join uDQj uDQk)
def uAIS:Plan:=⟨(6385/512),(25/2),2,10,10,8,10,12,1,96995131,13107188,906964266,1000000000,3526000000000,(76260178971/10144223596642304),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGl : Valid uAIS /\ Priced uAIS :=
  ub9 uAIS (by decide +kernel) (ub8 uAIS ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQl:Covers 10 8 10 12 1 (6385/512) (25/2):=
  cover_leaf uAIS uBGl.1 uBGl.2
theorem uBiL:Covers 10 8 10 12 1 (12582898/1048575) (25/2):= (join uDQf (join uDQi uDQl))
