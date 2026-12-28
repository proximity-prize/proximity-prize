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
def zhG:Plan:=⟨(71/10),(4597/640),2,8,4,4,6,7,0,96324311,7531718,1084518776,12672,34731648,(6820922067457/0x122e3fe9c0000000),⟨0,0,0,0,0,0,553,79⟩⟩
private theorem a7:Valid zhG/\yes zhG:=
 ub9 zhG (by decide +kernel) (ub8 zhG ⟨0,0,0,553,0⟩ ⟨0,0,0,553,0⟩ (by decide +kernel))
theorem zhQ:Covers 4 4 6 7 0 (71/10) (4597/640):=
 cover_leaf zhG a7.1 a7.2
def zhH:Plan:=⟨(4597/640),(465/64),2,8,4,4,6,7,0,96150641,7618553,1084518776,12672,34731648,(6814995578707/0x122e3fe9c0000000),⟨0,0,0,0,0,0,553,79⟩⟩
private theorem a8:Valid zhH/\yes zhH:=
 ub9 zhH (by decide +kernel) (ub8 zhH ⟨0,0,0,553,0⟩ ⟨0,0,0,553,0⟩ (by decide +kernel))
theorem zhR:Covers 4 4 6 7 0 (4597/640) (465/64):=
 cover_leaf zhH a8.1 a8.2
theorem zi0:Covers 4 4 6 7 0 (71/10) (465/64):=(join zhQ zhR)
def zhI:Plan:=⟨(465/64),(1508039/204800),2,8,4,4,6,7,0,95945441,7721153,1084518776,12672,34731648,(6807993128707/0x122e3fe9c0000000),⟨0,0,0,0,0,0,553,79⟩⟩
private theorem a9:Valid zhI/\yes zhI:=
 ub9 zhI (by decide +kernel) (ub8 zhI ⟨0,0,0,553,0⟩ ⟨0,0,0,553,0⟩ (by decide +kernel))
theorem zhS:Covers 4 4 6 7 0 (465/64) (1508039/204800):=
 cover_leaf zhI a9.1 a9.2
def zhJ:Plan:=⟨(1508039/204800),(764039/102400),0,6,4,4,6,7,0,70891199,7823752,1371687336,12672,18170496,(90366880073/0xda0619c0000000),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem ab:Valid zhJ/\yes zhJ:=
 ub9 zhJ (by decide +kernel) (ub8 zhJ ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem zhT:Covers 4 4 6 7 0 (1508039/204800) (764039/102400):=
 cover_leaf zhJ ab.1 ab.2
def zhK:Plan:=⟨(764039/102400),(392039/51200),0,6,4,4,6,7,0,70891199,8028952,1356403903,12672,18170496,(271100640219/0x286c8a5f8000000),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem ai:Valid zhK/\yes zhK:=
 ub9 zhK (by decide +kernel) (ub8 zhK ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem zhU:Covers 4 4 6 7 0 (764039/102400) (392039/51200):=
 cover_leaf zhK ai.1 ai.2
def zhL:Plan:=⟨(392039/51200),(206039/25600),0,6,4,4,6,7,0,70891199,8439350,1334106840,12672,18170496,(90366880073/0xd40cf240000000),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem aj:Valid zhL/\yes zhL:=
 ub9 zhL (by decide +kernel) (ub8 zhL ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem zhV:Covers 4 4 6 7 0 (392039/51200) (206039/25600):=
 cover_leaf zhL aj.1 aj.2
def zhM:Plan:=⟨(206039/25600),(113039/12800),0,6,4,4,6,7,0,70891199,9260147,1291641876,12672,18170496,(90366880073/0xcd4d0ae0000000),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem ak:Valid zhM/\yes zhM:=
 ub9 zhM (by decide +kernel) (ub8 zhM ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem zhW:Covers 4 4 6 7 0 (206039/25600) (113039/12800):=
 cover_leaf zhM ak.1 ak.2
def zhN:Plan:=⟨(113039/12800),(66539/6400),0,6,4,4,6,7,0,70891199,10901740,1208310091,12672,18170496,(271100640219/0x2402aca58000000),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem al:Valid zhN/\yes zhN:=
 ub9 zhN (by decide +kernel) (ub8 zhN ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem zhX:Covers 4 4 6 7 0 (113039/12800) (66539/6400):=
 cover_leaf zhN al.1 al.2
def zhO:Plan:=⟨(66539/6400),(43289/3200),0,6,4,4,6,7,0,70891199,14184926,1074942444,12672,18170496,(90366880073/0xaadb8520000000),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem am:Valid zhO/\yes zhO:=
 ub9 zhO (by decide +kernel) (ub8 zhO ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem zhY:Covers 4 4 6 7 0 (66539/6400) (43289/3200):=
 cover_leaf zhO am.1 am.2
def zhP:Plan:=⟨(43289/3200),(1979/100),0,6,4,4,6,7,0,70891199,20751300,880558496,12672,18170496,(271100640219/0x1a3e20d00000000),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem ao:Valid zhP/\yes zhP:=
 ub9 zhP (by decide +kernel) (ub8 zhP ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem zhZ:Covers 4 4 6 7 0 (43289/3200) (1979/100):=
 cover_leaf zhP ao.1 ao.2
theorem zi1:Covers 4 4 6 7 0 (465/64) (1979/100):=(join (join (join zhS zhT) (join zhU zhV)) (join (join zhW zhX) (join zhY zhZ)))
theorem KdG:Covers 4 4 6 7 0 (71/10) (1979/100):=(join zi0 zi1)
