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
def zjd:Plan:=⟨(1203/100),(1569/128),2,10,10,6,9,12,0,97496475,12853236,910184790,18432,64991232,(687800271107/91622200930467840),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem ak:Valid zjd/\yes zjd:=
 ub9 zjd (by decide +kernel) (ub8 zjd ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem zjm:Covers 10 6 9 12 0 (1203/100) (1569/128):=
 cover_leaf zjd ak.1 ak.2
def zje:Plan:=⟨(1569/128),(99/8),2,10,10,6,9,12,0,97250715,12976116,910184790,18432,64991232,(687085232387/91622200930467840),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem al:Valid zje/\yes zje:=
 ub9 zje (by decide +kernel) (ub8 zje ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem zjn:Covers 10 6 9 12 0 (1569/128) (99/8):=
 cover_leaf zje al.1 al.2
def zjf:Plan:=⟨(99/8),(1599/128),2,10,10,6,9,12,0,97004955,13098996,910184790,18432,64991232,(686370193667/91622200930467840),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem am:Valid zjf/\yes zjf:=
 ub9 zjf (by decide +kernel) (ub8 zjf ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem zjo:Covers 10 6 9 12 0 (99/8) (1599/128):=
 cover_leaf zjf am.1 am.2
theorem zjp:Covers 10 6 9 12 0 (1569/128) (1599/128):=(join zjn zjo)
def zjg:Plan:=⟨(1599/128),(407/32),2,10,10,6,9,12,0,96529819,13336564,906794900,82944,292322304,(9133170473/0x452ed68000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem ao:Valid zjg/\yes zjg:=
 ub9 zjg (by decide +kernel) (ub8 zjg ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zjq:Covers 10 6 9 12 0 (1599/128) (407/32):=
 cover_leaf zjg ao.1 ao.2
def zj1:Plan:=⟨(407/32),(3285/256),2,10,10,6,9,12,0,96292251,13455348,903430166,82944,292322304,(910458830477/0x1aeca00b0000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem a7:Valid zj1/\yes zj1:=
 ub9 zj1 (by decide +kernel) (ub8 zj1 ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zj7:Covers 10 6 9 12 0 (407/32) (3285/256):=
 cover_leaf zj1 a7.1 a7.2
def zj2:Plan:=⟨(3285/256),(1657/128),2,10,10,6,9,12,0,96054683,13574132,903430166,82944,292322304,(2728674155431/0x50c5e0210000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem a8:Valid zj2/\yes zj2:=
 ub9 zj2 (by decide +kernel) (ub8 zj2 ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zj8:Covers 10 6 9 12 0 (3285/256) (1657/128):=
 cover_leaf zj2 a8.1 a8.2
theorem zjr:Covers 10 6 9 12 0 (407/32) (1657/128):=(join zj7 zj8)
def zj3:Plan:=⟨(1657/128),(1671/128),2,10,10,6,9,12,0,95825309,13688819,900090311,82944,292322304,(2726065026181/0x50796eaa8000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem a9:Valid zj3/\yes zj3:=
 ub9 zj3 (by decide +kernel) (ub8 zj3 ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zj9:Covers 10 6 9 12 0 (1657/128) (1671/128):=
 cover_leaf zj3 a9.1 a9.2
def zj4:Plan:=⟨(1671/128),(1685/128),2,10,10,6,9,12,0,95595933,13803507,900090311,82944,292322304,(907818624727/0x1ad324e38000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem ab:Valid zj4/\yes zj4:=
 ub9 zj4 (by decide +kernel) (ub8 zj4 ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zja:Covers 10 6 9 12 0 (1671/128) (1685/128):=
 cover_leaf zj4 ab.1 ab.2
theorem zjs:Covers 10 6 9 12 0 (1657/128) (1685/128):=(join zj9 zja)
def zj5:Plan:=⟨(1685/128),(3397/256),2,10,10,6,9,12,0,95374749,13914099,896775058,82944,292322304,(4072838777333/0x784454088000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem ai:Valid zj5/\yes zj5:=
 ub9 zj5 (by decide +kernel) (ub8 zj5 ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zjb:Covers 10 6 9 12 0 (1685/128) (3397/256):=
 cover_leaf zj5 ai.1 ai.2
def zj6:Plan:=⟨(3397/256),(107/8),2,10,10,6,9,12,0,95153565,14024691,896775058,82944,292322304,(239361535909/0x71314008000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem aj:Valid zj6/\yes zj6:=
 ub9 zj6 (by decide +kernel) (ub8 zj6 ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zjc:Covers 10 6 9 12 0 (3397/256) (107/8):=
 cover_leaf zj6 aj.1 aj.2
theorem zjt:Covers 10 6 9 12 0 (1685/128) (107/8):=(join zjb zjc)
def zjh:Plan:=⟨(107/8),(1725/128),2,10,10,6,9,12,0,94940573,14131187,896775058,82944,292322304,(4065590209013/0x784454088000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem ap:Valid zjh/\yes zjh:=
 ub9 zjh (by decide +kernel) (ub8 zjh ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zju:Covers 10 6 9 12 0 (107/8) (1725/128):=
 cover_leaf zjh ap.1 ap.2
def zji:Plan:=⟨(1725/128),(869/64),2,10,10,6,9,12,0,94727581,14237683,893484137,82944,292322304,(4062034307573/0x77d357ec4000000),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem aq:Valid zji/\yes zji:=
 ub9 zji (by decide +kernel) (ub8 zji ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem zjv:Covers 10 6 9 12 0 (1725/128) (869/64):=
 cover_leaf zji aq.1 aq.2
theorem zjw:Covers 10 6 9 12 0 (107/8) (869/64):=(join zju zjv)
def zjj:Plan:=⟨(869/64),(3505/256),1,10,10,6,9,12,0,82690606,14356467,971953871,20736,55289088,(85104195365/0x4a7c38c1000000),⟨5670,630,630,0,0,1236,0,103⟩⟩
private theorem av:Valid zjj/\yes zjj:=
 ub9 zjj (by decide +kernel) (ub8 zjj ⟨0,0,1236,0,0⟩ ⟨630,0,1236,0,0⟩ (by decide +kernel))
theorem zjx:Covers 10 6 9 12 0 (869/64) (3505/256):=
 cover_leaf zjj av.1 av.2
def zjk:Plan:=⟨(3505/256),(1767/128),1,10,10,6,9,12,0,82571822,14475251,971953871,20736,55289088,(595358761475/0x209658d47000000),⟨5670,630,630,0,0,1236,0,103⟩⟩
private theorem aw:Valid zjk/\yes zjk:=
 ub9 zjk (by decide +kernel) (ub8 zjk ⟨0,0,1236,0,0⟩ ⟨630,0,1236,0,0⟩ (by decide +kernel))
theorem zjy:Covers 10 6 9 12 0 (3505/256) (1767/128):=
 cover_leaf zjk aw.1 aw.2
theorem zjz:Covers 10 6 9 12 0 (869/64) (1767/128):=(join zjx zjy)
def zjl:Plan:=⟨(1767/128),(1979/100),0,6,10,6,9,12,0,70891199,20751300,880558496,10368,19049472,(271100640219/0x1a3e20d00000000),⟨0,0,0,0,0,1356,0,113⟩⟩
private theorem aA:Valid zjl/\yes zjl:=
 ub9 zjl (by decide +kernel) (ub8 zjl ⟨0,0,1356,0,0⟩ ⟨0,0,1356,0,0⟩ (by decide +kernel))
theorem zjA:Covers 10 6 9 12 0 (1767/128) (1979/100):=
 cover_leaf zjl aA.1 aA.2
theorem KdI:Covers 10 6 9 12 0 (1203/100) (1979/100):=(join (join (join zjm zjp) (join zjq zjr)) (join (join zjs zjt) (join zjw (join zjz zjA))))
