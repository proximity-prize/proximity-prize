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
def uAODa:Plan:=⟨(71/10),(4597/640),2,8,4,4,6,7,0,96324311,7531718,1084518776,10000000000,27408181817856,(6820922067457/1310054814792548352),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private theorem uAODa_ok68 : Valid uAODa ∧ Priced uAODa :=
  ub9 uAODa (by decide +kernel) (ub8 uAODa ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide +kernel))
theorem uAODa_cover:Covers 4 4 6 7 0 (71/10) (4597/640):=
  cover_leaf uAODa uAODa_ok68.1 uAODa_ok68.2
def uAODb:Plan:=⟨(4597/640),(465/64),2,8,4,4,6,7,0,96150641,7618553,1084518776,10000000000,27408181817856,(6814995578707/1310054814792548352),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private theorem uAODb_ok68 : Valid uAODb ∧ Priced uAODb :=
  ub9 uAODb (by decide +kernel) (ub8 uAODb ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide +kernel))
theorem uAODb_cover:Covers 4 4 6 7 0 (4597/640) (465/64):=
  cover_leaf uAODb uAODb_ok68.1 uAODb_ok68.2
theorem uDY5:Covers 4 4 6 7 0 (71/10) (465/64):=join uAODa_cover uAODb_cover
def uAOEaaaaaaa:Plan:=⟨(465/64),(1508039/204800),2,10,4,4,6,7,0,107760641,7721153,983735140,10000000000,33670000000000,(2213580660037/297078064750264320),⟨0,0,0,0,0,0,546875000,78125000⟩⟩
private theorem uAOEaaaaaaa_ok68 : Valid uAOEaaaaaaa ∧ Priced uAOEaaaaaaa :=
  ub9 uAOEaaaaaaa (by decide +kernel) (ub8 uAOEaaaaaaa ⟨0,0,0,546875000,0⟩ ⟨0,0,0,546875000,0⟩ (by decide +kernel))
theorem uAOEaaaaaaa_cover:Covers 4 4 6 7 0 (465/64) (1508039/204800):=
  cover_leaf uAOEaaaaaaa uAOEaaaaaaa_ok68.1 uAOEaaaaaaa_ok68.2
def uAOEaaaaaab:Plan:=⟨(1508039/204800),(764039/102400),0,6,4,4,6,7,0,70891199,7823752,1371687336,10000000000,14339090909056,(90366880073/61368252588097536),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem uAOEaaaaaab_ok68 : Valid uAOEaaaaaab ∧ Priced uAOEaaaaaab :=
  ub9 uAOEaaaaaab (by decide +kernel) (ub8 uAOEaaaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem uAOEaaaaaab_cover:Covers 4 4 6 7 0 (1508039/204800) (764039/102400):=
  cover_leaf uAOEaaaaaab uAOEaaaaaab_ok68.1 uAOEaaaaaab_ok68.2
theorem uAOEaaaaaa_cover:Covers 4 4 6 7 0 (465/64) (764039/102400):=join uAOEaaaaaaa_cover uAOEaaaaaab_cover
def uAOEaaaaab:Plan:=⟨(764039/102400),(392039/51200),0,6,4,4,6,7,0,70891199,8028952,1356403903,10000000000,14339090909056,(271100640219/182053450110992384),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem uAOEaaaaab_ok68 : Valid uAOEaaaaab ∧ Priced uAOEaaaaab :=
  ub9 uAOEaaaaab (by decide +kernel) (ub8 uAOEaaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem uAOEaaaaab_cover:Covers 4 4 6 7 0 (764039/102400) (392039/51200):=
  cover_leaf uAOEaaaaab uAOEaaaaab_ok68.1 uAOEaaaaab_ok68.2
theorem uAOEaaaaa_cover:Covers 4 4 6 7 0 (465/64) (392039/51200):=join uAOEaaaaaa_cover uAOEaaaaab_cover
def uAOEaaaab:Plan:=⟨(392039/51200),(206039/25600),0,6,4,4,6,7,0,70891199,8439350,1334106840,10000000000,14339090909056,(90366880073/59686929658019840),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem uAOEaaaab_ok68 : Valid uAOEaaaab ∧ Priced uAOEaaaab :=
  ub9 uAOEaaaab (by decide +kernel) (ub8 uAOEaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem uAOEaaaab_cover:Covers 4 4 6 7 0 (392039/51200) (206039/25600):=
  cover_leaf uAOEaaaab uAOEaaaab_ok68.1 uAOEaaaab_ok68.2
theorem uAOEaaaa_cover:Covers 4 4 6 7 0 (465/64) (206039/25600):=join uAOEaaaaa_cover uAOEaaaab_cover
def uAOEaaab:Plan:=⟨(206039/25600),(113039/12800),0,6,4,4,6,7,0,70891199,9260147,1291641876,10000000000,14339090909056,(90366880073/57787079328792576),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem uAOEaaab_ok68 : Valid uAOEaaab ∧ Priced uAOEaaab :=
  ub9 uAOEaaab (by decide +kernel) (ub8 uAOEaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem uAOEaaab_cover:Covers 4 4 6 7 0 (206039/25600) (113039/12800):=
  cover_leaf uAOEaaab uAOEaaab_ok68.1 uAOEaaab_ok68.2
theorem uAOEaaa_cover:Covers 4 4 6 7 0 (465/64) (113039/12800):=join uAOEaaaa_cover uAOEaaab_cover
def uAOEaab:Plan:=⟨(113039/12800),(66539/6400),0,6,4,4,6,7,0,70891199,10901740,1208310091,10000000000,14480909100544,(271100640219/162176635133493248),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private theorem uAOEaab_ok68 : Valid uAOEaab ∧ Priced uAOEaab :=
  ub9 uAOEaab (by decide +kernel) (ub8 uAOEaab ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide +kernel))
theorem uAOEaab_cover:Covers 4 4 6 7 0 (113039/12800) (66539/6400):=
  cover_leaf uAOEaab uAOEaab_ok68.1 uAOEaab_ok68.2
theorem uAOEaa_cover:Covers 4 4 6 7 0 (465/64) (66539/6400):=join uAOEaaa_cover uAOEaab_cover
def uAOEab:Plan:=⟨(66539/6400),(43289/3200),0,6,4,4,6,7,0,70891199,14184926,1074942444,10000000000,14480909100544,(90366880073/48092110854815744),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private theorem uAOEab_ok68 : Valid uAOEab ∧ Priced uAOEab :=
  ub9 uAOEab (by decide +kernel) (ub8 uAOEab ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide +kernel))
theorem uAOEab_cover:Covers 4 4 6 7 0 (66539/6400) (43289/3200):=
  cover_leaf uAOEab uAOEab_ok68.1 uAOEab_ok68.2
theorem uAOEa_cover:Covers 4 4 6 7 0 (465/64) (43289/3200):=join uAOEaa_cover uAOEab_cover
def uAOEb:Plan:=⟨(43289/3200),(1979/100),0,6,4,4,6,7,0,70891199,20751300,880558496,10000000000,14752727272192,(271100640219/118186560704217088),⟨0,0,0,0,0,0,1320233586,188604798⟩⟩
private theorem uAOEb_ok68 : Valid uAOEb ∧ Priced uAOEb :=
  ub9 uAOEb (by decide +kernel) (ub8 uAOEb ⟨0,0,0,1320233586,0⟩ ⟨0,0,0,1320233586,0⟩ (by decide +kernel))
theorem uAOEb_cover:Covers 4 4 6 7 0 (43289/3200) (1979/100):=
  cover_leaf uAOEb uAOEb_ok68.1 uAOEb_ok68.2
theorem uDY6:Covers 4 4 6 7 0 (465/64) (1979/100):=join uAOEa_cover uAOEb_cover
theorem uBix:Covers 4 4 6 7 0 (71/10) (1979/100):= (join uDY5 uDY6)
