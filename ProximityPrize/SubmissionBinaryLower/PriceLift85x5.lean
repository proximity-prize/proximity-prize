import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x0
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x23
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85Join70E64
import ProximityPrize.SubmissionBinaryLower.Rates85StableP3263
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryG64Bound64
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower
open W75
open Lean (RArray)
noncomputable section
namespace uga.Frame
open FQ RationalRows
open ube.ubf
private theorem _l0 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _lB {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C E 0 0 0 true false=true) (h:0<=d.total P z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):holds (coords z) r:=Lift85.lfB hc h
private theorem xx3 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.VLI hc ha h
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem jHT {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.FP3 hc ha hz h
private theorem qMO {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.FMm hc ha h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uCKY (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F620 z:=le_refl (0:ℚ)
theorem uCKZ (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F621 z:=
 let d:Line53:=⟨79093719,70559115,-82484051,20125319,46883760,-67005235,-13888995,0,3981901,100000000,1563155,-16493538,-26893871,0,2810331,0,557214⟩
 _lB 1 d 1262421 770099 (by decide +kernel) (pay d 1262421 770099 ⟨by decide,by decide,by decide,uDFR⟩)
theorem uAfs (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):F622 z:=
 let d:Line53:=⟨100000000,743197,-100000000,25758401,43523760,-68538964,-41722583,1533115,14425452,-100000000,2094201,-342983,743197,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE6⟩⟩)
theorem FHn (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):FxV z:=
 let d:Line53:=⟨100000000,89540093,-100000000,37788357,31890703,-24793410,-12393616,181974,8597890,0,0,100000000,-28913616,6437242,2798128,1235230,239183⟩
 xx3 1 d 798146 (by decide +kernel) ha (pay d 798146 ⟨by decide,by decide,by decide,uBDN⟩)
theorem uAw4 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=T0 16 z d+C*z.mix):F624 z:=le_refl (0:ℚ)
theorem uAw5 (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F625 z:=
 let d:Line53:=⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBYa⟩)
theorem uAw6 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=T0 16 z d+C*z.mix):F626 z:=le_refl (0:ℚ)
theorem uCKb (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F627 z:=le_refl (0:ℚ)
theorem uCKc (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F628 z:=le_refl (0:ℚ)
theorem uAft (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F629 z:=
 let d:Line53:=⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDd6⟩)
theorem uAw7 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):F630 z:=
 let d:Line53:=⟨100000000,100000000,-87284435,20540448,51583919,-34908307,-22473345,0,6852195,0,1312203,13937816,-21078494,0,1766442,0,1578877⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDDv⟩)
theorem uAfu (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):jUT z:=
 let d:Line53:=⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDdz⟩)
theorem uAw8 (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F632 z:=le_refl (0:ℚ)
theorem uAfv (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F633 z:=le_refl (0:ℚ)
theorem uAw9 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F634 z:=le_refl (0:ℚ)
theorem uCKd (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 16 d C E -> 0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F635 z:=le_refl (0:ℚ)
theorem uAxA (z:wb9) (pay:∀ (d:Line53),ub6 .p 16 d -> 0<=T0 16 z d):F636 z:=le_refl (0:ℚ)
theorem uAxB (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F637 z:=
 let d:Line53:=⟨100000000,91261270,-93218092,13954377,59987183,-73888950,-15004896,0,4964278,100000000,2278173,8988877,-29991160,9807940,1870579,1171851,3218159⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDC0⟩)
theorem uAxC (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F638 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDq⟩⟩)
theorem uAxD (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):F639 z:=le_refl (0:ℚ)
theorem VIq (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):FJd z:=
 let d:Line53:=⟨100000000,36321,-100000000,39222822,43421807,-24249544,-24515989,0,1206950,0,0,100000000,-21407886,0,2558809,0,1277727⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDE8⟩)
theorem uAfw (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C -> 0<=T0 64 z d+C*z.mix):F641 z:=
 let d:Line53:=⟨93987912,78175786,-94690744,16082723,60680476,-76712616,-23465828,0,8435891,100000000,1849385,2661879,-22980224,0,138843,2180100,1790242⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDFe⟩)
theorem uCKe (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F642 z:=
 let d:Line53:=⟨90550324,86052022,-100000000,22684834,58584155,-81265156,-14479619,0,1244466,0,1885231,-22048435,-32114002,0,3333730,0,948110⟩
 _lB 1 d 1195931 771938 (by decide +kernel) (pay d 1195931 771938 ⟨by decide,by decide,by decide,uDFS⟩)
theorem uAxE (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):F643 z:=le_refl (0:ℚ)
theorem uCKf (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F644 z:=
 let d:Line53:=⟨89402542,82503627,-96244615,18321558,59875131,-78192737,-14691559,0,3599065,100000000,1820479,-18226627,-32433274,0,2972448,0,1853250⟩
 _lB 1 d 0 974948 (by decide +kernel) (pay d 0 974948 ⟨by decide,by decide,by decide,uDCl⟩)
theorem uCKg (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F645 z:=le_refl (0:ℚ)
theorem uCKh (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F646 z:=le_refl (0:ℚ)
theorem uCKi (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F647 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,44093359,38759206,-58519236,-14451793,8586676,16119957,100000000,0,-16964145,-32788107,9300712,2206456,1282871,1445515⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFk⟩)
theorem uCKj (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F648 z:=le_refl (0:ℚ)
theorem uAxF (z:wb9) (pay:∀ (d:Line53),ub6 .p 16 d -> 0<=T0 16 z d):F649 z:=le_refl (0:ℚ)
theorem uAfx (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0<=T0 512 z d+C*z.mix):F650 z:=
 let d:Line53:=⟨98390600,9398961,-100000000,-2466063,78692710,-76189888,-12872973,0,100000000,-100000000,3329032,5048770,-34585941,100000000,1850411,1931526,2413395⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDEI⟩)
theorem uCKk (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F651 z:=
 let d:Line53:=⟨97085010,85971782,-100000000,20074279,61200040,-81271575,-14462094,0,2076701,0,1887288,-18174797,-33085541,0,3090529,0,798099⟩
 _lB 1 d 1610211 975989 (by decide +kernel) (pay d 1610211 975989 ⟨by decide,by decide,by decide,uDCh⟩)
theorem uCKl (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=T0 128 z d+C*z.mix):F652 z:=
 let d:Line53:=⟨100000000,100000000,-99061122,20887467,59545996,-80432067,-15794174,0,2403230,99059726,1469008,100000000,-31988729,681,3102974,0,1648761⟩
 _lC 1 d 790712 (by decide +kernel) (pay d 790712 ⟨by decide,by decide,by decide,uDD7⟩)
theorem uAxG (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):F653 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,30045186,51701168,-81718148,0,0,28501581,-100000000,1238667,100000000,-48052305,100000000,2814207,702877,2331188⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEf⟩)
theorem uCKm (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F654 z:=
 let d:Line53:=⟨96237471,85213773,-100000000,21492168,59726171,-81216258,-12306544,0,1510279,0,1901389,-14938683,-35927066,8226371,3428152,13267,757757⟩
 _lB 1 d 2562020 726 (by decide +kernel) (pay d 2562020 726 ⟨by decide,by decide,by decide,uDD5⟩)
theorem uAxH (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0<=T0 2048 z d+C*z.mix):F655 z:=le_refl (0:ℚ)
theorem uAfy (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F656 z:=
 let d:Line53:=⟨92823160,67259726,-100000000,17036912,62904547,-79907763,-17983629,0,46291751,-390,2238274,3355646,-30356472,100000000,1260321,2428531,3020803⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEq⟩)
theorem uAxI (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):F657 z:=le_refl (0:ℚ)
theorem uAfz (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F658 z:=le_refl (0:ℚ)
theorem jxF (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):jlJ z:=
 let d:Line53:=⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩)
theorem uCKn (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F660 z:=
 let d:Line53:=⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩
 jHT 1 d 1583910 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩)
theorem uAxK (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0<=T0 1024 z d+C*z.mix):F661 z:=le_refl (0:ℚ)
theorem uAf0 (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):F662 z:=le_refl (0:ℚ)
theorem uCKo (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F663 z:=
 let d:Line53:=⟨99599660,84814770,-100000000,24014053,57181462,-81184793,-13183858,0,2184775,99989279,1909150,-13462547,-35374244,9264939,3478973,1212551,209192⟩
 _lB 1 d 2668388 12064 (by decide +kernel) (pay d 2668388 12064 ⟨by decide,by decide,by decide,uDD6⟩)
theorem uAxL (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F664 z:=le_refl (0:ℚ)
theorem uCKp (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F665 z:=
 let d:Line53:=⟨95622417,84315658,-100000000,19416398,61747117,-81154035,-13874250,0,2990407,99990520,1918632,-10173546,-34729399,0,3429239,0,482133⟩
 _lB 1 d 2022163 1145732 (by decide +kernel) (pay d 2022163 1145732 ⟨by decide,by decide,by decide,uDEH⟩)
theorem uAxM (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F666 z:=le_refl (0:ℚ)
theorem uCKq (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F667 z:=le_refl (0:ℚ)
theorem uCKr (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F668 z:=le_refl (0:ℚ)
theorem uCKs (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F669 z:=le_refl (0:ℚ)
theorem uCKt (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F670 z:=le_refl (0:ℚ)
theorem uCKu (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F671 z:=
 let d:Line53:=⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩
 qMO 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩)
theorem FP5 (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):jLz z:=
 let d:Line53:=⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩)
theorem uCKw (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F673 z:=le_refl (0:ℚ)
theorem uAxN (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):F674 z:=
 let d:Line53:=⟨100000000,91444028,-100000000,13366494,68498256,-81813063,-23003476,0,7626990,-9899733,2272375,3384029,-26084948,47799,125312,3186157,1806424⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDC4⟩)
end uga.Frame
section
namespace ube.ubf
theorem qdf:JRulesB72 .e .psi 256 ⟨85117823,85117823,-59301857,12294964,47013985,-59308808,-9652372,0,3918039,103986151,1409826,18680775,-26045660,383068,2475771,0,1322147⟩ 160231 820493:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.q.hL
  have G:=h.q.he.1
  have J:=h.limit
  have K:=h.cz
  have M:=h.q.hr
  have Q:=h.q.he.2
  have m:=h.pay.pos
  have x:=h.pay.pole.1
  have YA:=h.q.hv.2
  have YF:=h.so
  have YG:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,j,R,kz,YE,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,I,YL,g⟩|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩:=cost
  ·have f:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,O,d,YB⟩|⟨YD,O,d,YB,YK⟩:=uqn (mix) D (by decide)
   ·obtain V|V:=ubS h.q.hp (by decide) (11)
    ·obtain N|N:=ubS h.q.hp (by decide) (0)
     ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain ⟨S,s⟩|⟨S,s⟩|⟨S,s,YC,YJ⟩|⟨S,s,YC,YJ⟩|⟨S,s,YC,YJ⟩|⟨S,s,YC,YJ⟩|⟨S,s,YC,YJ⟩:=h.ucJ
       ·exact Zne 27 YE D j R re YB K f m g B I C S A E
       ·exact Zrs 1 YE D R j re YB K f m g B I n l A E
       ·exact Zab 21 Q YC N D s
       ·exact Zab 21 Q YC N D s
       ·exact Zab 21 Q YC N D s
       ·exact Zab 21 Q YC N D s
       ·exact Zab 21 Q YC N D s
      ·exact ZkR 1 J P ya D j R re YB K f m g B I C x A E
     ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·exact Zne 23 j D YF ez N YB K g f m I B YG n x A E
      ·exact Zne 23 j D YF ez N YB K g f m I B YG n x A E
    ·obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (16)
     ·exact ZqQ 19 uv D n h.pay.floor YF ez V az N ay YB K g f I B E YG A
     ·exact ZqQ 18 uv D h.pay.floor YF n YB K g f N ya I B ez V Q E YG A
   ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
    ·exact Zrs 0 YE D R j ue YK YB f m g B I l E x A
    ·exact ZkR 2 J V ya D R j ue YK YB f m g B I l E x A
  ·have f:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,O⟩|⟨YD,O,d⟩:=uhz (mix) D (by decide)
   ·obtain V|⟨V,YI⟩|V:=h.noGPay
    ·exact Zae 9 G D V az YF hz.hw YG YA C
    ·exact ZqQ 23 O K YI h.pay.floor I f F j D R M B yn ya ez A G C
    ·obtain ⟨N,W⟩|⟨N,W⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩:=h.ucJ
     ·exact ZqQ 22 O W V K f I F D R j av B yn ya YA A G C
     ·exact ZpO 21 D V W O K f I B F J j ez E Q n A l
     ·exact ZdD 15 N n O K f U I B F J D R G E M A C
     ·obtain P|P|P|⟨P,YH⟩|P|P|P:=h.zero67
      ·exact yk 8 N P
      ·exact gk 0 W P
      ·exact ZdD 14 N n O K f P I B F J D R E M A G C
      ·exact ZdD 1 O K f YH I B F D R ue n l J E C M A
      ·exact ZkR 0 N U n P D R O K f yn ya I B F E C M A
      ·exact ZdD 10 N n P D R G O K f I B F J E C M A
      ·exact ZdD 11 N n P O K f I B F J D R G E C M A
     ·obtain P|P|P|⟨P,YH⟩|P|P|P:=h.zero67
      ·exact yk 8 N P
      ·exact gk 0 W P
      ·exact ZdD 18 N U P n O K f I B F D R E M G A C
      ·exact ZdD 9 U P O K f I B F D R ue E C n l M A
      ·exact ZqQ 27 N o n P D R O K f I B F E yn ya G A C
      ·exact ZdD 19 N U P n O K f D R G I B F E C M A
      ·exact ZdD 20 N U P n O K f I F B D R G E M A C
     ·obtain P|P|P|⟨P,YH⟩|P|P|P:=h.zero67
      ·exact yk 8 N P
      ·exact gk 0 W P
      ·exact ZdD 14 N n O K f P I B F J D R E M A G C
      ·exact ZdD 1 O K f YH I B F D R ue n l J E C M A
      ·exact ZdD 17 N U P n O K f I B F D R G E C M A
      ·exact ZdD 10 N n P D R G O K f I B F J E C M A
      ·exact ZdD 11 N n P O K f I B F J D R G E C M A
     ·obtain P|⟨P,YH⟩:=h.neg hz
      ·obtain S|S|S|⟨S,s⟩|S|S|S:=h.zero67
       ·exact yk 8 N S
       ·exact gk 0 W S
       ·exact ZdD 14 N n O K f S I B F J D R E M A G C
       ·exact ZdD 13 N n O K f s I B F D R P J E C M A
       ·exact ZdD 21 N U S n O K f I F B D R G E M A C
       ·exact ZdD 10 N n S D R G O K f I B F J E C M A
       ·exact ZdD 11 N n S O K f I B F J D R G E C M A
      ·obtain S|S|S|⟨S,s⟩|S|S|S:=h.zero67
       ·exact yk 8 N S
       ·exact gk 0 W S
       ·exact ZdD 3 O K f S I B F J j G D n A M P E l
       ·exact ZdD 2 O K f s I B F J j ue D M n A E P l
       ·exact ZqQ 24 O K f S I B F j G D M n yn ya A E l P
       ·exact ZpO 24 S O K f I B F J j ue D M n A E l P
       ·exact ZpO 25 S O K f I B F J j ue D M n A E l P
   ·obtain V|⟨V,YI⟩|V:=h.noGPay
    ·exact Zae 9 G D V az YF hz.hw YG YA C
    ·exact ZqQ 25 d YI h.pay.floor O I f F j D R M B yn ya ez A G C
    ·obtain ⟨N,W⟩|⟨N,W⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩:=h.ucJ
     ·exact ZqQ 26 d W V O f I F D R j av B yn ya YA A G C
     ·exact ZpO 22 D V W d O f I B F J j ez E Q n A l
     ·exact ZdD 16 N n d O f U I B F J D R G E M A C
     ·exact ZdD 4 d O f U I B F D R J j Q E C n A l
     ·exact ZqQ 20 yn ya U D o R ue j d O f I B F n l C A
     ·exact ZdD 5 V U D d O f I F B J j ez Q E n A l
     ·exact ZdD 7 V U D d O f I B F J j ez A Q E n l
  ·have f:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,O⟩:=ugc (mix) D (by decide)
   obtain V|⟨V,YI⟩|V:=h.noGPay
   ·exact Zae 14 G D V az YF hz.hw YG YA C
   ·exact ZpO 27 O K YI h.pay.floor I f F B av j D R M ez A G C
   ·obtain ⟨N,W⟩|⟨N,W⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩:=h.ucJ
    ·exact ZpO 26 O W V K f I F av j B D R M YA A G C
    ·exact ZpO 23 D V W O K f I B F J j ez E Q n A l
    ·exact ZdD 12 N n O K f U I B F J D R G E M A C
    ·exact ZdD 0 O K f U I B F D R J j Q E C n A l
    ·exact ZqQ 21 yn ya U D o R ue j O K f I B F n l C A
    ·exact ZdD 6 V U D O K f I F B J j ez Q E n A l
    ·exact ZdD 8 V U D O K f I B F J j ez A Q E n l
  ·have f:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,O⟩:=ugT (mix) D (by decide)
   exact Zrs 2 O K rb f I B F n D R j um A ez G C
  ·have f:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,O,d⟩|⟨YD,O,d⟩|⟨YD,O⟩:=uqo (mix) D (by decide)
   ·exact Zne 25 YF uk n I D YE d K f F m B YG A ez Q E
   ·exact Zne 26 YF uk n I D YE d O f F m B YG A ez Q E
   ·obtain V|V:=ubS h.q.hp (by decide) (63)
    ·exact Zai 9 C YD YE ez V
    ·exact Zne 24 YF uk n O I YE kz ez V K f m B F YG A E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 s x hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,m,uk,ur,ue,g,l,ay,j,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pos
  have D:=h.q.hi
  have E:=h.q.hL
  have I:=h.pay.pole.1
  have J:=h.q.he.1
  have M:=h.cz
  have N:=h.q.hv.1
  have Q:=h.b0
  have V:=h.q.he.2
  have W:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside s hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨B,F⟩|⟨B,F⟩|⟨B,F,f⟩|⟨B,F,f⟩|⟨B,F⟩:=cost
  obtain ⟨R,O⟩|⟨R,O,P⟩:=ulh (ucN mix hp) B (by decide);obtain K|K:=hf;obtain n|n:=ubV hb0 (by decide) (-49);exact ZsO 13 h.pay.floor O lf F n j K m M S E uk h.q.hK I x V D A;exact ZsO 15 O M h.pay.floor F n S m E j uk un x V K D I A s;exact Zrt 2 B O F W K M S C E j Q m g l N I s A J D;obtain K|K:=hf;exact Zro 2 um R F W o P M S E C j Q x J A K D s;exact Zrt 1 B F W K P M S C E j Q m g l N I s A J D
  obtain ⟨R,O,P⟩:=uet (ucN mix hp) B (by decide);obtain K|K:=hf;exact Zro 1 um B W o P M F S E C j Q x J A K D s;obtain n|n:=h.far1 s more B;obtain YA|YA:=ubS h.q.hp (by decide) (140);exact Zsr 23 m o P M F S E C j W B K YA V A Q N g l s;obtain U|⟨U,d⟩|⟨U,d⟩|⟨U,d⟩:=h.bucket s;exact ZsO 19 m B K W o P M F S E C h.q.hc Q A x YA U J D;exact Zsr 12 m B o W K P M S C F E d N Q g l U A J D;exact Zsr 14 m B o W K P M S C F E j N Q g l U A J D;exact Zsr 13 m B o W K P M S C F E d N Q g l U A J D
  exact Zsr 15 m B o W K P M S C F E j N Q g l n A J D;obtain ⟨R,O,P⟩|⟨R,O⟩:=umh (ucN mix hp) B (by decide);exact Zro 3 um ef f B o P M S C j O Q x J gr s A D;exact Zix 2 O M S h.pay.floor m f E j R gr hw her x h.q.hv.2 o I A D
  obtain ⟨R,O⟩:=uqh (ucN mix hp) B (by decide);exact Zix 1 O M S h.pay.floor m f E j B gr hw her x V o I A D
  obtain ⟨R,O⟩:=uqi (ucN mix hp) B (by decide);exact Zix 0 O M S h.pay.floor m F E j B gr hw her x V o I A D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev j V hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,l,f,s,m,uk,x,ue,n,o,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.pay.pole.1
  have K:=h.q.hc
  have N:=h.cz
  have P:=h.so
  have Q:=h.b0
  have W:=h.q.hv.1
  have g:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=g;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step j
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;obtain S|S:=ubS h.q.hp (by decide) (134);exact Zqz 21 m I f P hs S wx3 N O B wx1 hL K Q E wx0 A W n o j;exact Zrt 13 wx0 I m f wx3 N P hs wx1 O B hL K Q A V J S C E
  exact ZsO 24 s f wx3 N P hs wx1 O B hL K Q V C I wx0 A E j;obtain I|I:=nu;exact Zqz 23 I P hs wx7 N O B wx3 K wx1 Q wx0 m n o W F j A C E;exact ZsO 25 s f wx7 N P hs wx3 O B wx1 K Q V C I wx0 A E j;obtain I|I:=nu;exact Zqz 24 I P hs wx7 N O B wx3 K wx1 Q wx0 m n o W F j A C E;exact ZsO 26 s f wx7 N P hs wx3 O B wx1 K Q V C I wx0 A E j;obtain I|I:=nu;exact Zrt 4 wx5 N wx2 O B lmu I K m x P hs rv Q J g F A C E;obtain S|⟨S,YA⟩:=uca nuq;exact ZsO 27 s f wx5 N P hs wx2 O B wx0 K Q V C I S A J E
  exact Zro 0 wx5 N h.q.hs hs wx2 O B wx0 K V ue x g F A J E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain U|U:=nu;exact Zqz 22 U P hs w71 y71 lmu hL N O B d Q m n o W F J A C E;obtain I|⟨I,YB⟩:=uca nuq;exact Zix 3 l f w71 N P hs y71 O B lmu d U I J Q V C A E;exact ZsO 14 w71 N h.q.hs hs y71 O B I d V rv U J x g F A E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have E:=h.q.hv.1
  have F:=h.q.hc
  have J:=h.q.hi
  have K:=h.pay.pos
  have M:=h.q.hL
  have N:=h.cz
  have Q:=high.w2
  have j:=h.b0
  have n:=h.so
  have YH:=h.q.hv.2
  have YI:=h.q.he.2
  have YJ:=h.q.ha
  have YR:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,P,U,YE⟩|⟨D,P,U⟩|⟨D,P,U⟩|⟨D,P⟩|⟨D,P,U,YE⟩|⟨D,P,U⟩|⟨D,P,U,_⟩|⟨D,P⟩:=one
   ·have W:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨g,V,m,YC⟩:=wcn (extra) D (by decide)
    exact Zaa 9 E YJ D B n YH hw j hg
   ·have W:0<=yJ:=by clear*-jm D;omega
    obtain ⟨g,V,m⟩:=wco (extra) D (by decide)
    exact Zaa 16 E YJ D B n YH hw j hg
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,V,m⟩:=uqj (extra) D (by decide)
    exact Zsr 10 B l n D hw m N U W K P F h.pay.pole.1 av A j yn ya hg E
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,V⟩:=uqk (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (115)
    ·obtain O|O:=step53 e (0)
     ·exact Zam 15 E D n l j B YJ hg S O
     ·obtain R|R:=ubS h.q.hp (by decide) (114)
      ·exact Zah 15 YI D n j B R YH YJ E hg
      ·obtain YB|⟨YB,YL,YN,YK,YW,YV⟩:=h.vCases
       ·exact ZsO 20 av D B n o V N P W M K F j A I R YB J O
       ·exact Zai 23 YI D YK B S YL hg
    ·obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·exact ZsO 21 av D B n o V N P W M K F j A l I S C J
     ·exact Zrt 6 um D o n B V N W K P F M E j O ya hg A C J
   ·have W:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨g,V,m,YC⟩:=uql (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (102)
    ·obtain O|O:=step53 i (0)
     ·exact Zsr 18 av D o la B S YC N W K YE F P A E j yn ya O hg
     ·exact Zsr 16 av D o n B YC N W K YE F P j yn ya hg A l E O
    ·obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain YB|YB:=ubS h.q.hp (by decide) (103)
       ·exact Zsr 26 av o YC N W K YE F D P B R ay A l S C I J
       ·exact Zsr 25 av o YC N W h.pay.floor YE F P D A B R ay l YB C J I
      ·exact Zsr 17 av D o n B YC N W K YE F P E j R ya hg A C J
     ·exact Zrt 7 um D o n B YC N W K YE F P E j O ya hg A C J
   ·have W:0<=yJ:=by clear*-jm D;omega
    obtain ⟨g,V,m⟩:=uqm (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (89)
    ·obtain O|O:=step53 i (0)
     ·exact Zar 7 YI D la B S YJ j E hg O
     ·exact Zsr 19 av D o n B m N W K U F M j yn ya hg A l E O
    ·obtain ⟨O,f⟩|O|⟨O,f,YD,x⟩|⟨O,f,YD,x⟩:=h.ueM high
     ·exact ZsO 7 D n av B m N l W K I U F M j S O A J C
     ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact ZsO 23 av o m N W K U F M D B O A l S C I J
      ·exact Zac 4 ya R O
     ·obtain R|R:=ubS h.q.hp (by decide) (90)
      ·exact ZsO 8 D O o n B R m N W K U M F J j A E f hg
      ·exact ZgZ 27 D O n o m N U W M K F j A l I R C J
     ·exact ZsO 10 B O o h.pay.floor YD D n m N W U F M J A j YI E hg
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,V,m,_⟩:=uiO (extra) D (by decide)
    obtain ⟨S,s⟩|⟨S,s,YG,YF⟩|⟨S,s,YG,YF⟩|⟨S,s,YG,YF,YT⟩|⟨S,s,YG,YF,YT⟩:=h.ubv high
    ·exact Zrt 8 Q s h.pay.floor av D l lm B yn ya m N W U P F A C I
    ·obtain O|O:=ubS h.q.hp (by decide) (85)
     ·obtain R|R:=step53 p (834)
      ·obtain YB|YB:=step53 i (0)
       ·exact Zaq 23 E YF R D YG O YJ YB
       ·exact Zsr 11 B S o YF D s m N U W P F l A yn ya YH I YB
      ·exact Zrt 5 YG D B lm O m N W U R F P o av yn ya A hg un
     ·obtain ⟨R,YP⟩|R|⟨R,YP,YS,YO⟩|⟨R,YP,YS,YO⟩:=h.ueM high
      ·exact yk 8 S R
      ·exact Zix 8 S o m N W YF U F P D A l B R O C J I
      ·exact ZsO 11 B S o YO D s l O m N W U F P YP A J I
      ·exact ZsO 12 B S YG o YO D s l O m N W U F P A J I
    ·obtain O|⟨O,f,YD,x,YM,Yf⟩:=h.vCases
     ·obtain R|R:=ubS h.q.hp (by decide) (85)
      ·exact Zrt 12 S s o YF D lm R B m N W U P F yn ya A I O
      ·exact Zix 9 S o m N W YF U F P B D YR A R s J I O
     ·exact Zag 9 YI YG Q J f O
    ·exact Zix 10 S s o YF D B lm m N U W P F A l E C I
    ·exact Zix 10 S s o YF D B lm m N U W P F A l E C I
   ·have W:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨g,V⟩:=ued (extra) D (by decide)
    obtain ⟨S,s⟩|S:=se I D
    ·simp only at s
     obtain ⟨O,f⟩|⟨O,f,YD,x⟩|⟨O,f,YD,x⟩|⟨O,f,YD,x,YM⟩|⟨O,f,YD,x,YM⟩:=h.ubv high
     ·exact Zrt 9 Q f h.pay.floor av D l lm B yn ya V N W s M F A C I
     ·exact Zix 4 O f o x D B Q V N s W M F A C J E I
     ·obtain R|R:=ubS h.q.hp (by decide) (85)
      ·exact ZsO 22 av f x D Q lm B R V N s W M F o A I un
      ·obtain ⟨YB,YL⟩|YB|⟨YB,YL,YN,YK⟩|⟨YB,YL,YN,YK⟩:=h.ueM high
       ·exact yk 8 O YB
       ·exact ZaC 26 J Q f YD B R I YB
       ·exact ZsO 9 B O f o YK D YN l R V N W s F M A J I
       ·exact ZsO 16 l YR O YK lm D Q f o V N s W M F A J I
     ·exact Zix 11 O f o x D B lm V N s W M F A l E C I
     ·obtain R|R:=ubS h.q.hp (by decide) (85)
      ·exact Zak 24 E B f lm R l YH hg
      ·exact Zix 7 O o V N s W M x F D B lm l J A R C I
    ·obtain ⟨O,f⟩|⟨O,f,YD,x⟩|⟨O,f,YD,x⟩|⟨O,f,YD,x,YM⟩|⟨O,f,YD,x,YM⟩:=h.ubv high
     ·exact Zrt 10 Q f h.pay.floor av S l lm B yn ya V N W P M F A C I
     ·exact Zix 5 O f o x S B Q V N P W M F A C J E I
     ·exact ZsO 17 l YR O x lm S Q f o V N P W M F A J I
     ·exact Zix 12 O f o x S B lm V N P W M F A l E C I
     ·exact Zix 12 O f o x S B lm V N P W M F A l E C I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain d|⟨d,YQ⟩|d:=hb2 I
   ·exact Zsr 27 av d o n B y2 N W K y M YA E j yn ya I A C J
   ·exact Zsr 20 av d o n B y2 N W K y YA YQ E j yn ya I A C J
   ·obtain ⟨g,V⟩|⟨g,V,m,YC⟩|⟨g,V,m,YC⟩|⟨g,V,m,YC,YU⟩|⟨g,V,m,YC,YU⟩:=h.ubv high
    ·exact Zrt 11 Q V h.pay.floor av d l lm B yn ya y2 N W y M YA A C I
    ·exact Zix 6 g V o YC d B Q y2 N y W M YA A C J E I
    ·exact ZsO 18 l YR g YC lm d Q V o y2 N y W M YA A J I
    ·exact Zix 13 g V o YC d B lm y2 N y W M YA A l E C I
    ·exact Zix 13 g V o YC d B lm y2 N y W M YA A l E C I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain d|⟨d,YQ,Yj⟩|d:=hb3 I
   ·exact Zrt 3 d n B y2 N W K y M cm j av yn ya E h.pay.pole.1 I A C J
   ·exact Zsr 21 av d o n Q y2 N y W K cm lm I YQ j yn ya A C J
   ·exact Zsr 22 av l o h.pay.floor d Q lm B y2 N y W M cm yn ya A C I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain d|d:=ubV hb0 (by decide) (26)
   ·exact Zsr 24 av o y2 N n Q B lm I W K y M YA j yn ya A C J
   ·exact Zrt 0 av d n Q B cm lm o y2 N W K y M j yn ya A C J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qcN (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jj4 z:=by
 have h:=pay ⟨85117823,85117823,-59301857,12294964,47013985,-59308808,-9652372,0,3918039,103986151,1409826,18680775,-26045660,383068,2475771,0,1322147⟩ (160231) (820493) ⟨by decide,by decide,by decide,qdf⟩
 dsimp only [jj4,holds,coords,qLS,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3281972:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qlS:JRulesB72 .e .psi 512 ⟨4000000500,4000000500,-3999999980,824415225,2676397482,-3500812568,-610483229,0,229590892,1232778744,71010162,1032957096,-1472972983,2427107,141298505,0,79994385⟩ 0 46957403:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,x,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hL
  have G:=h.q.hi
  have I:=h.limit
  have K:=h.cz
  have M:=h.q.hr
  have O:=h.q.he.1
  have Q:=h.q.he.2
  have V:=h.pay.pos
  have W:=h.q.hv.2
  have YA:=h.pay.pole.1
  have YI:=h.so
  have YJ:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,f,P,kz,YF,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,F,YM,g⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  ·have S:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,j,YH,YL⟩|⟨YD,j,YH,YL,YN⟩:=uqn (mix) D (by decide)
   ·obtain n|n:=ubS h.q.hp (by decide) (3)
    ·obtain N|N:=ubS h.q.hp (by decide) (0)
     ·obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain ⟨s,d⟩|⟨s,d⟩|⟨s,d,YB,YG⟩|⟨s,d,YB,YG⟩|⟨s,d,YB,YG⟩|⟨s,d,YB,YG⟩|⟨s,d,YB,YG⟩:=h.ucJ
       ·exact ZpG 24 h.q.hs D f P l K S V g F C B s A G
       ·exact ZpG 23 h.q.hK D P f l K S V g C F m A x G
       ·exact Zab 21 Q YB N D d
       ·exact Zab 21 Q YB N D d
       ·exact Zab 21 Q YB N D d
       ·exact Zab 21 Q YB N D d
       ·exact Zab 21 Q YB N D d
      ·obtain s|s:=step53 e (0)
       ·exact ZgS 13 K S V g C F YA D A f x hz.hw ar J ya N s
       ·obtain YK|YK:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
        ·exact ZpG 16 s f D P l K S V g C F B YA A G
        ·exact Zag 0 Q B ez I YK ya N
     ·exact ZpG 15 f D YI ez N K V g S F C YJ m YA A G
    ·exact ZpG 20 uv D YI m K V g S F C YJ n ez W A G
   ·exact ZpG 21 YF f D P l YL S V g C F B YA A G
  ·have S:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,j⟩|⟨YD,j,YH⟩:=uhz (mix) D (by decide)
   ·obtain n|⟨n,YE⟩|n:=h.noGPay
    ·exact Zae 10 O D n az YI hz.hw YJ W B
    ·exact Zfv 1 W P YE h.pay.floor az f ez D hz.hw l K F S E C A
    ·obtain ⟨N,R⟩|⟨N,R⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩:=h.ucJ
     ·exact Zfv 4 W P R n az f D ez hz.hw l K S F C E A
     ·exact ZcO 26 D n R K S F C E I f ez Q G m A x
     ·exact Zfv 18 K U I D P G S F C E f O m A x B
     ·obtain J|J|J|⟨J,YC⟩|J|J|J:=h.zero67
      ·exact yk 8 N J
      ·exact gk 0 R J
      ·exact Zfv 25 N m K J I D P G S F C E M A O B
      ·exact Zfv 13 K YC I D P G S F C E f O m A B x
      ·exact Zfv 7 P U J D f hz.hw K S F C E G B m A x
      ·exact Zfv 15 K J I D P G S F C E m A f O B x
      ·exact Zfv 16 K J I D P G S F C E m A f O B x
     ·exact Zfv 8 M U o D P ue l K m x S F C E B A
     ·obtain J|J|J|⟨J,YC⟩|J|J|J:=h.zero67
      ·exact yk 8 N J
      ·exact gk 0 R J
      ·exact Zfv 25 N m K J I D P G S F C E M A O B
      ·exact Zfv 12 K YC I D P ue m x S F C E B l M A
      ·exact Zji 3 N U J m K S F E D P hz.hw G C B M A
      ·exact Zfv 14 K J I D P ue m x S F C E l B A M
      ·exact Zfv 26 N m K J D P hz.hw I G S F C E B A M
     ·obtain J|J|J|⟨J,YC⟩|J|J|J:=h.zero67
      ·exact yk 8 N J
      ·exact gk 0 R J
      ·exact Zfv 25 N m K J I D P G S F C E M A O B
      ·exact Zfv 12 K YC I D P ue m x S F C E B l M A
      ·exact Zji 5 N U J m K D P hz.hw G S F E C B M A
      ·obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact ZgS 12 K J S D P ue G F C E m x s ay B A M
       ·exact ZgS 14 N m K J S F C E D P ez I s ya B M A
      ·exact Zfv 27 N m K J I D P G O S F C E B A M
   ·obtain n|⟨n,YE⟩|n:=h.noGPay
    ·exact Zae 10 O D n az YI hz.hw YJ W B
    ·exact Zfv 2 W P YE h.pay.floor az f ez D hz.hw l j F S E C A
    ·obtain ⟨N,R⟩|⟨N,R⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩:=h.ucJ
     ·exact Zfv 5 W P R n az f D ez hz.hw l j S F C E A
     ·exact ZcO 27 D n R j S F C E I f ez Q G m A x
     ·exact Zfv 23 j U I D P G S F C E f O m A x B
     ·exact Zfv 20 j S U F C E I D P f Q G m A B x
     ·exact Zfv 9 M U o D P ue l j m x S F C E B A
     ·obtain J|J|J|⟨J,YC⟩|J|J|J:=h.zero67
      ·exact yk 8 N J
      ·exact gk 0 R J
      ·exact Zji 0 N m j J I D P G S F C E M A O B
      ·exact Zfv 21 j YC I D P ue m x S F C E B l M A
      ·exact Zji 4 N U J m j S F E D P hz.hw G C B M A
      ·exact Zfv 22 j J I D P ue m x S F C E l B A M
      ·exact Zji 1 N m j J D P hz.hw I G S F C E B A M
     ·obtain J|J|J|⟨J,YC⟩|J|J|J:=h.zero67
      ·exact yk 8 N J
      ·exact gk 0 R J
      ·exact Zji 0 N m j J I D P G S F C E M A O B
      ·exact Zfv 21 j YC I D P ue m x S F C E B l M A
      ·exact Zji 6 N U J m j D P hz.hw G S F E C B M A
      ·exact Zfv 22 j J I D P ue m x S F C E l B A M
      ·exact Zji 2 N m j J I D P G O S F C E B A M
  ·have S:-2048<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,j⟩:=ugc (mix) D (by decide)
   obtain n|⟨n,YE⟩|n:=h.noGPay
   ·exact Zae 15 O D n az YI hz.hw YJ W B
   ·exact Zfv 3 W P YE h.pay.floor az f ez D hz.hw l K F S E C A
   ·obtain ⟨N,R⟩|⟨N,R⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩:=h.ucJ
    ·exact Zfv 6 W P R n az f D ez hz.hw l K S F C E A
    ·exact Zfv 0 D n R K S F C E I f ez Q G m A x
    ·exact Zfv 19 K U I D P G S F C E f O m A x B
    ·exact Zfv 11 K S U F C E I D P f Q G m A B x
    ·exact Zfv 10 M U o D P ue l K m x S F C E B A
    ·exact Zfv 24 n U D K S F E C I f ez Q A G m x
    ·exact Zfv 17 K U D P S F C E I f ez Q m A G x
  ·have S:-2048<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,j⟩:=ugT (mix) D (by decide)
   exact ZpG 22 O rb D P f K S m um F C E A W B
  ·have S:-2048<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,j,YH⟩|⟨YD,j,YH⟩|⟨YD,j⟩:=uqo (mix) D (by decide)
   ·exact ZpG 17 YI uk m F D YF K V S E C YJ ez Q A G
   ·exact ZpG 18 YI uk m F D YF j V S E C YJ ez Q A G
   ·exact ZpG 19 YI uk m F YD YF K V S E C YJ ez Q A G
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,f,g,W,uk,ur,ue,x,d,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have E:=h.pay.pos
  have F:=h.q.hi
  have K:=h.q.hL
  have M:=h.cz
  have Q:=h.so
  have R:=h.b0
  have j:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-2048<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨D,I⟩|⟨D,I⟩|⟨D,I,P⟩|⟨D,I,P⟩|⟨D,I⟩:=cost
  obtain ⟨O,N⟩|⟨O,N,s⟩:=ulh (ucN mix hp) D (by decide);obtain J|J:=hf;exact ZhP 0 lf h.pay.floor I M W S K U uk l B A J ie F V C;exact ZhQ 4 D I Q J M W S E f B K U F R x d A C V;obtain J|J:=hf;exact Zlz 27 g O I Q f M E S K U R A ie J F C V;exact ZhQ 4 D I Q J M W S E f B K U F R x d A C V
  obtain ⟨O,N,s⟩:=uet (ucN mix hp) D (by decide);obtain J|J:=hf;exact Zlz 23 D Q M J F g l E I S K U R B A C V;obtain o|o:=h.far1 V more D;obtain n|n:=ubS h.q.hp (by decide) (281);obtain m|m:=step53 i (0);exact Zah 4 C D Q R J n h.q.ha m h.q.hv.1 V;exact Zof 25 W D f Q J M j E S K I U R m A C x d V;exact Zjj 19 D U Q J M E I S K R W g l n C B A F;exact Zof 21 D Q J M W S E f B I K U F R x d A C o;obtain ⟨O,N,s⟩|⟨O,N⟩:=umh (ucN mix hp) D (by decide);obtain J|J:=hf
  exact ZsL 0 g D P Q f M E S N U R A ie J F C V;exact ZhP 11 D P Q W J M S E U N R B l V her A C F;exact ZhP 8 M S h.pay.floor W f B P K U O gr hw her A C j F
  obtain ⟨O,N⟩:=uqh (ucN mix hp) D (by decide);exact ZhP 7 M S h.pay.floor W f B P K U D gr hw her A C j F
  obtain ⟨O,N⟩:=uqi (ucN mix hp) D (by decide);exact ZhP 6 M S h.pay.floor W f B I K U D gr hw her A C j F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev j x hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,n,l,uk,ur,d,yn,m,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.2
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  have U:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step j
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,S⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain K|K:=nu;exact ZpP 11 K O hs N B S hL wx1 J P wx0 F l U E yn m A C j;obtain Q|Q:=ubS h.q.hp (by decide) (383);obtain V|V:=step53 k (254);exact ZbE 4 U wx0 K hk O h.q.hv.2 P j V
  exact ZhP 5 n f N S B wx1 J hL hk A V x K wx0 Q C j;exact ZsL 1 n f N B O hs wx1 S hL J P A x Q C I F;obtain K|K:=nu;exact ZpP 12 K O hs N B S wx1 wx3 J P wx0 F l U E yn m A C j;exact ZhP 2 n f N B O hs wx3 S wx1 J P K wx0 A x F C j;obtain K|K:=nu;exact ZpP 13 K O hs N B S wx1 wx3 J P wx0 F l U E yn m A C j;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (255);exact ZhP 3 n f N B O hs wx3 S wx1 J P K wx0 A x F C j;exact ZhQ 0 n f N h.pay.floor O hs wx3 S wx1 J P h.limit h.q.hv.2 U Q m A C I
  obtain K|K:=nu;exact ZhQ 3 N B wx2 S lmu K J O hs I P l rv d C F E un A;obtain Q|⟨Q,YH⟩:=uca nuq;exact ZhP 4 n f N B O hs wx2 S wx0 J P K Q A x F I C;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain W|⟨W,YC,YF,YE,YD,YB⟩:=h.vCases;obtain YA|YA:=step53 k (0);exact ZsL 3 N S B wx2 J d hk O P wx0 h.q.hK F f A I un W;exact Zlz 26 hk d N S B wx2 J C wx0 E A F I YA W;exact ZsL 2 N B O hs wx2 S wx0 J P E A C F rv I YB W;obtain W|⟨W,YC,YF,YE,YD,YB⟩:=h.vCases
  exact ZhQ 6 uk f N B O hs wx2 S wx0 J P h.limit F V m A C I W;exact Zac 6 m V YC
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67
  have S:=rest3 (by omega);norm_num[urn,eSpec] at S;obtain s|s:=nu;exact ZpP 10 N y71 lmu O s hs d S B g P l U yn m A F E I C;obtain K|⟨K,o⟩:=uca nuq;exact ZhP 1 n f N B O hs y71 S lmu g s K I P A x F C;obtain Q|⟨Q,YH,YK,YJ,YI,YG⟩:=h.vCases;obtain V|V:=step53 k (0);exact ZhP 9 N S B y71 re hk O P g K o I f uk un A F Q;exact Zjj 21 hk d N S B y71 C g K o I E A F V Q;exact ZhP 10 N B O hs y71 S K g o I P E A C F rv YG Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.2
  have E:=h.q.hc
  have I:=h.q.hv.1
  have J:=h.q.hv.2
  have K:=h.pay.pole.1
  have M:=h.cz
  have N:=h.pay.pos
  have O:=h.q.hL
  have Q:=high.w2
  have U:=h.q.hi
  have o:=h.b0
  have YE:=h.so
  have YM:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,l⟩|⟨F,l⟩|⟨F,l⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,P,W,YF⟩|⟨D,P,W⟩|⟨D,P,W⟩|⟨D,P⟩|⟨D,P,W,YF⟩|⟨D,P,W⟩|⟨D,P,W,_⟩|⟨D,P⟩:=one
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,YC,YJ,Yf⟩:=wcn (extra) D (by decide)
    exact Zaa 10 I YM D B YE J hw o hg
   ·have f:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,YC,YJ⟩:=wco (extra) D (by decide)
    exact Zaa 17 I YM D B YE J hw o hg
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,YC,YJ⟩:=uqj (extra) D (by decide)
    exact ZhQ 1 I av hw s la D B M N W f P E yn ya C A o hg
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,YC⟩:=uqk (extra) D (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (229)
    ·exact Zah 16 C D YE o B V J YM I hg
    ·exact Zof 22 D B la M U av f N s K P O E yn ya C hg A o
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,YC,YJ,Yf⟩:=uql (extra) D (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (204)
    ·exact ZhQ 2 I av s la M N YF f D B V P E yn ya C A o hg
    ·obtain S|S:=ubS h.q.hp (by decide) (205)
     ·exact Zjj 20 D YE av B M f N F YF E P V C J o A K U
     ·exact Zlz 24 D YE M N YF f S ie uv s P E o K A U F
   ·have f:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,YC,YJ⟩:=uqm (extra) D (by decide)
    obtain V|V:=ubS h.q.hp (by decide) (178)
    ·exact Zah 25 C D YE o B V J YM I hg
    ·obtain S|S:=ubS h.q.hp (by decide) (179)
     ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain YG|⟨YG,YU,Yo,YT,Yn,Ym⟩:=h.vCases
       ·exact Zjj 27 YE av D la B s V M N W f O E F o A U YG
       ·exact Zal 3 C D YT B S YU hg
      ·exact Zof 27 av s M N W f O E YE D I o A B R ya S C hg
     ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2)
      ·exact Zlz 25 D YE M N W f O S ie uv s E o K A U F
      ·exact Zof 23 D YE B M uv s K f N W O E U o R ya hg A C
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,YC,YJ,_⟩:=uiO (extra) D (by decide)
    obtain ⟨V,m⟩|⟨V,m,YH,YB⟩|⟨V,m,YH,YB⟩|⟨V,m,YH,YB,YW⟩|⟨V,m,YH,YB,YW⟩:=h.ubv high
    ·exact ZhQ 8 Q m h.pay.floor av D J lm B M yn ya f W E P C A F
    ·obtain S|S:=ubS h.q.hp (by decide) (170)
     ·obtain R|R:=step53 p (1653)
      ·exact ZbP 12 C YB S D m B R J I F
      ·exact ZhQ 7 Q D YH B S M f F W R P E s av yn ya A un
     ·exact Zjj 25 B V m s YB D YH ie S M f W E P A U F
    ·obtain ⟨S,j⟩|S|⟨S,j,YA,d⟩|⟨S,j,YA,d⟩:=h.ueM high
     ·exact yk 8 V S
     ·obtain R|R:=ubS h.q.hp (by decide) (170)
      ·exact ZaB 17 C B Q m lm R YM hg
      ·exact ZaC 27 U Q m YH B R F S
     ·exact Zjj 26 B V m s d D YA ie M W f P E U A j F
     ·obtain R|R:=ubS h.q.hp (by decide) (170)
      ·exact Zaj 21 C J m lm R j hg
      ·obtain YG|YG:=step53 p (1654)
       ·obtain YI|⟨YI,YN,YS,YR,YQ,YP⟩:=h.vCases
        ·exact ZhP 16 V d lm high.w5 D s YG M f W E P R C A F YI
        ·exact yk 5 j YN
       ·obtain YI|⟨YI,YN,YS,YR,YQ,YP⟩:=h.vCases
        ·exact ZhP 17 V d s D B lm R M f W YG P E A U F YI
        ·exact yk 5 j YN
    ·exact ZhP 13 V m s YB D B lm M W f P E ie J A I F
    ·exact ZhP 13 V m s YB D B lm M W f P E ie J A I F
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YD,YC⟩:=ued (extra) D (by decide)
    obtain ⟨V,m⟩|V:=se F D
    ·simp only at m
     obtain ⟨S,j⟩|⟨S,j,YA,d⟩|⟨S,j,YA,d⟩|⟨S,j,YA,d,YO⟩|⟨S,j,YA,d,YO⟩:=h.ubv high
     ·exact ZhQ 9 Q j h.pay.floor av D J lm B M yn ya f m E O C A F
     ·exact ZhQ 12 S YA s d D Q B M yn ya m f O E A C I F
     ·obtain R|⟨R,n,g,x,YL,Ys⟩:=h.vCases
      ·exact ZhQ 11 S s M d m f O D B lm j E yn ya A C F R
      ·exact Zag 9 C YA Q U n R
     ·exact ZhP 14 S j s d D B lm M m f O E ie J A I F
     ·exact ZhP 14 S j s d D B lm M m f O E ie J A I F
    ·obtain S|⟨S,j,YA,d,YO,YV⟩:=h.vCases
     ·obtain ⟨R,n⟩|⟨R,n,g,x⟩|⟨R,n,g,x⟩|⟨R,n,g,x,YL⟩|⟨R,n,g,x,YL⟩:=h.ubv high
      ·exact ZhP 12 Q n h.pay.floor av V B lm M J I f P E O C A F
      ·exact ZhQ 13 R g s x V Q B M yn ya P f O E A C I F
      ·exact ZhQ 10 R s M x P f O V B lm n E yn ya A C F S
      ·exact ZhP 15 R n s x V B lm M P f O E ie J A I F
      ·exact ZhP 15 R n s x V B lm M P f O E ie J A I F
     ·obtain ⟨R,n⟩|⟨R,n,g,x⟩|⟨R,n,g,x⟩|⟨R,n,g,x,YL⟩|⟨R,n,g,x,YL⟩:=h.ubv high
      ·exact yk 8 YO R
      ·exact Zjj 24 B x V Q M P f O E U j K A C YV F S
      ·exact Zag 9 C g Q U j S
      ·exact Zad 0 ie Q n j S
      ·exact Zad 0 ie Q n j S
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   obtain YK|⟨YK,Yj⟩|YK:=hb2 F
   ·exact ZhQ 5 YK B la M U av f N s K y O l yn ya C A o F
   ·exact Zof 24 YK B la M U av f N s K y Yj l yn ya C A o F
   ·exact Zof 26 av ie s h.pay.floor YK Q lm B M y f O l yn ya A C F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact Zjj 22 B la Q lm av M f N y O s cm F C U o K A
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact Zjj 23 B la Q lm av M F f N y O s l C U o K A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xdI (z:wb9) (J:ℚ) (b:J+2048<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jv7 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,824415225,2676397482,-3500812568,-610483229,0,229590892,1232778744,71010162,1032957096,-1472972983,2427107,141298505,0,79994385⟩ (0) (46957403) ⟨by decide,by decide,by decide,qlS⟩
 dsimp only [jv7,holds,coords,xKv,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (187829612:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzy (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):qZY z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qcJ:Rules53 .p 32 ⟨2484180,2484180,-1136420,205323,1129094,-1334277,-431085,28950,195023,1970673,62094,266309,-400170,1354225,0,0,66714⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,S,uv,av,uk,ur,ue,l,ya,V,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.pay.pos
  have F:=h.q.he.1
  have G:=h.cz
  have J:=h.q.he.2
  have K:=h.q.hi
  have N:=h.limit
  have j:=h.q.hv.2
  have s:=h.q.ha
  have YC:=h.q.hr
  have YD:=h.so
  have YE:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,o,O,kz,YA,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨D,E,f,U⟩|⟨D,E,f,U,YG⟩|⟨D,E⟩|⟨D,E,f⟩|⟨D,E⟩|⟨D,E,f⟩|⟨D,E,f⟩|⟨D,E⟩:=cost
  obtain ⟨I,P⟩|⟨I,P⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩:=h.ucJ;exact Zhb 27 uk o D ue O l C U B A I K G;obtain M|⟨M,m⟩:=h.neg hz;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zhb 25 h.q.hs l D O o C U B S K A G un;exact Zhc 0 N ya Q D O C S I U B M K A G;exact Zhb 9 YA l D o C U B S M A G K un;exact Zhb 4 R P D O V C S I A U B J K G;exact Zhb 4 R P D O V C S I A U B J K G;exact Zhb 4 R P D O V C S I A U B J K G;exact Zhb 6 R W O az D P C V U S I B A G
  exact Zhb 8 R W O az D P C V U S I B A G;exact Zhb 26 h.q.hs l D O ue S C YG B A h.pay.pole.1 K U;obtain I|⟨I,P⟩|I:=h.noGPay;obtain ⟨M,m⟩|⟨M,m⟩|⟨M,m,YB,g⟩|⟨M,m,YB,g⟩|⟨M,m,YB,g⟩|⟨M,m,YB,g⟩|⟨M,m,YB,g⟩:=h.ucJ;exact ZkI 19 I m D O o av l C E s B F G A;exact ZkI 16 D I m N V C S M E B G n F A;obtain Q|Q|Q|Q|⟨Q,d⟩|Q|Q|Q:=h.ucM;exact yk 8 M Q;exact gk 0 m Q;exact Zhb 13 l g S M D O YC n E B Q F G A;exact ZkI 20 I Q N D O hz.hw C V S M E B F G;exact Zhc 1 V d S M E B N D O YC j F A G
  exact Zhb 5 YB Q D O az V S M E B F j A G;exact Zhb 10 Q V S M E B N D O YC j F A G;exact Zhb 11 Q V S M N E B D O YC j F G A;exact ZkI 23 I g D O N n o re V E B S un G;exact Zhb 7 YB g D O az V S M E B n F A G;exact ZkI 21 I g D N C V E S M B n G j A;exact ZkI 22 I g D V N YC S M E B n j A G;exact ZkI 24 h.pay.floor P D O o av C l E s B F G A;obtain M|⟨M,m⟩:=h.cash67;obtain ⟨Q,d⟩|⟨Q,d⟩|⟨Q,d,YF,x⟩|⟨Q,d,YF,x⟩|⟨Q,d,YF,x⟩|⟨Q,d,YF,x⟩|⟨Q,d,YF,x⟩:=h.ucJ;exact yk 8 M Q;exact ZkI 17 D I d V N o n J A E B S un G
  exact Zhb 23 I x N D O C V S M E B F G A;exact ZkI 26 n x D O o ue N V E B K S un G;exact Zhb 7 YF x D O az V S M E B n F A G;exact Zhb 21 I x D O N re n V E S M B A G;exact Zhb 22 I x D O N re n V S M E B A G;exact Zhb 12 l m ur D O az s E M B K G F A;obtain I|⟨I,P⟩|I:=h.noGPay;exact ZkI 18 I D O l s C f B o YC F h.pay.pole.1 E A;exact ZkI 25 h.pay.floor P D O o av C l f s B F E A;exact Zhb 19 I S av l D O az s f F B j E A;obtain I|⟨I,P⟩|I:=h.noGPay;exact Zhb 24 az I D O V C S um E B G n F A
  exact Zhb 3 P l h.pay.floor D O o av s E B n F G A;exact Zhb 20 I S av l D O az s E B G n F A;exact Zhb 0 YD l S uk D YA C f B YE n J G K;exact Zhb 1 YD l S uk D YA C f B YE n J E K;obtain ⟨I,P⟩|⟨I,P⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩:=h.ucJ;exact Zhb 2 P av E D uk YA V C B n J I G K;obtain M|M:=ubS h.q.hp (by decide) (7);exact Zai 6 A D YA n M;obtain Q|Q:=ubV hb0 (by decide) (-3);exact ZkI 27 YD l E Q YA C S I B YE n J K G;exact Zhb 18 Q P E YD V n M J C S I B YE G K
  exact Zhb 14 D E R P YD V C S I B YE n J G K;exact Zhb 17 D W E R P YD V S I A B K YE J G;exact Zhb 14 D E R P YD V C S I B YE n J G K;exact Zhb 15 D W E R P YD V n S I B YE A J G;exact Zhb 16 D W E R P YD V S I B YE n J A G
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 R Q hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,s,j,N,f,O,m,o,x,W,n,V,S,g⟩:=h.basics
  have A:=h.pay.pos
  have D:=h.q.hi
  have F:=h.pay.pole.1
  have I:=h.q.he.1
  have K:=h.cz
  have P:=h.b0
  have U:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨E,B⟩|⟨E,B,J⟩|⟨E,B,J⟩|⟨E,B⟩:=ucN cost hp
  obtain C|C:=hf;exact ZkJ 26 W B U m N F A Q I P S C D K R;exact Zjk 5 E B U C W A O h.q.ha F S I h.q.hv.1 P D K R;exact Zjk 6 B U O N f V A J P S Q I gr R D K;obtain C|C:=hf;exact ZkJ 1 E U O N j V A J P S Q I C D K R;exact ZkJ 2 E W ef O C N A J P S F gr I R D K;obtain C|⟨C,M⟩|⟨C,M⟩|⟨C,M⟩:=h.bucket R;exact ZkJ 25 W h.pay.floor O N F E Q her hw gr B h.q.hc C D K;exact ZkJ 13 U O N f ef Q V A P B M hw gr C K D;exact ZkJ 15 U O N f ef Q V A P B S hw gr C K D;exact ZkJ 14 U O N f ef Q V A P B M hw gr C K D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev f U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,x,j,uv,V,uk,o,ue,S,ya,s,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.q.hc
  have K:=h.cz
  have N:=h.so
  have O:=h.b0
  have W:=h.q.hv.1
  have g:=h.q.hr
  have l:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=g;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step f
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,R⟩|⟨I,R,P,Q⟩|⟨I,R,P,Q⟩|⟨I,R,P⟩:=eqn;obtain E|E:=nu;exact Zim 24 E N hs S A R O I F V l C B W f D K;exact Zim 20 V j x s A N O hs R F U B E I D K f;obtain E|E:=nu;exact Zim 25 E N hs S A Q O I F V l C B W f D K;exact Zim 21 V j x s A N O hs Q F U B E I D K f;obtain E|E:=nu;exact Zim 26 E N hs S A Q O I F V l C B W f D K;exact Zim 22 V j x s A N O hs Q F U B E I D K f;obtain E|E:=nu;exact ZkJ 27 S A N O hs P F U B C o J g D K
  obtain n|n:=step53 k (1);obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkJ 16 N S hk A j o P F O U B J g D K;exact Zjk 4 j uk N O A P hs F U B h.limit m ya J K D;exact Zjk 2 S A P F o hk rv U B C J n K D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact Zim 27 h.q.hs N y I hs S O A V l C d B W D K J;obtain E|⟨E,YA⟩:=uca nuq;exact Zim 19 V j uv s A N O hs y d U B I E J D K;exact Zim 23 S A N hs y rv I o g O d C J B D K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,x,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hc
  have K:=h.cz
  have M:=high.w2
  have P:=h.b0
  have V:=h.so
  have g:=h.pay.pole.1
  have YE:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,W⟩|⟨J,W⟩|⟨J,W⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨I,Q,R,YD⟩|⟨I,Q,R⟩|⟨I,Q,R⟩|⟨I,Q⟩|⟨I,Q,R,YD⟩|⟨I,Q,R⟩|⟨I,Q,R,_⟩|⟨I,Q⟩:=one;exact Zaa 6 B YE I A V h.q.hv.2 hw P hg;exact Zaa 13 B YE I A V h.q.hv.2 hw P hg;exact ZkJ 21 la m av x n V I A hw D R F K hg P B;exact ZkJ 3 I la A x D Q F av m g C E B P hg K;obtain O|O:=ubS h.q.hp (by decide) (12);exact ZkJ 19 n la I A O x D YD F g av P K un B hg;obtain N|N:=step53 e (0);obtain s|s:=step53 k (19);exact Zak 9 B I V n P O N s
  exact Zjk 3 m av x A D YD I O n B F J s K E;exact ZkJ 4 I x V D uv m g YD F P J O E K N;obtain O|O:=ubS h.q.hp (by decide) (10);exact Zah 22 h.q.he.2 I V P A O h.q.hv.2 YE B hg;obtain N|N:=ubS h.q.hp (by decide) (11);obtain s|s:=step53 e (0);exact Zam 17 B I V n P A YE hg N s;obtain YG|⟨YG,YK⟩:=h.cash67;exact ZkJ 17 V x la I A hg D m YG R F P O E K s;exact ZkJ 7 I x V av A D hg R F B P YG O E K s;obtain s|s:=ubS h.q.hp (by decide) (12);exact ZkJ 6 I V A av m ay D R F P n J N C K E
  exact ZkJ 5 I A V ay D m uv R F P n J s C E K;obtain ⟨O,o⟩|⟨O,o,YF,YA⟩|⟨O,o,YF,YA⟩|⟨O,o,YF,YA,YJ⟩|⟨O,o,YF,YA,YJ⟩:=h.ubv high;exact Zjk 11 M o x h.pay.floor av I A d R F n C B K J;obtain ⟨N,S⟩|N|⟨N,S,l,U⟩|⟨N,S,l,U⟩:=h.ueM high;exact yk 8 O N;exact ZkJ 22 o x YA I A M R m O C F E B K J;exact Zjk 10 YF U I n o A ay R m O F S E K J;exact ZkJ 20 n U I YF o A ay R m O F S E K J;exact Zjk 15 M YA A I high.w5 ay R n E F m K uv un J;exact Zjk 7 o YA I A d ay R m O F K n C B J
  exact Zjk 7 o YA I A d ay R m O F K n C B J;obtain ⟨O,o⟩|O:=se J I;simp only at o;obtain ⟨N,S⟩|⟨N,S,l,U⟩|⟨N,S,l,U⟩|⟨N,S,l,U,YH⟩|⟨N,S,l,U,YH⟩:=h.ubv high;exact Zjk 12 M S x h.pay.floor av I A d Q F n C B K J;exact ZkJ 23 S x U I A M Q m N C F E B K J;exact Zjk 16 M U A I high.w5 ay Q n E F m K uv un J;exact Zjk 8 S U I A d ay Q m N F K n C B J;exact Zjk 8 S U I A d ay Q m N F K n C B J;obtain ⟨N,S⟩|⟨N,S,l,U⟩|⟨N,S,l,U⟩|⟨N,S,l,U,YH⟩|⟨N,S,l,U,YH⟩:=h.ubv high
  exact Zjk 13 M S x h.pay.floor av O A d Q F n C B K J;exact ZkJ 24 S x U O A M Q m N C F E B K J;exact Zjk 17 M U A O high.w5 ay Q n E F m K uv un J;exact Zjk 9 S U O A d ay Q m N F K n C B J;exact Zjk 9 S U O A d ay Q m N F K n C B J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨f,j⟩|⟨f,j,YC,YB⟩|⟨f,j,YC,YB⟩|⟨f,j,YC,YB,YI⟩|⟨f,j,YC,YB,YI⟩:=h.ubv high;exact ZkJ 18 V x la av M A d D y W J P f C K E;exact Zjk 1 x D la M d y m f YE W J P B C K E;exact ZkJ 11 A x la M d av j D W J y P m un K E;exact ZkJ 8 A V j d ay D y m f P W J n E K C;exact ZkJ 8 A V j d ay D y m f P W J n E K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjk 14 M x la A d av m D y cm J P g C E K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨f,j⟩|⟨f,j,YC,YB⟩|⟨f,j,YC,YB⟩|⟨f,j,YC,YB,YI⟩|⟨f,j,YC,YB,YI⟩:=h.ubv high;exact ZkJ 10 A x V av d M D cm y P W f C B K E;exact Zjk 0 x D V M d cm y m f P W YE B C K E;exact ZkJ 12 A x la M d av j D cm W y P m un K E;exact ZkJ 9 A V j d ay D cm y m f P W n E K C;exact ZkJ 9 A V j d ay D cm y m f P W n E K C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xVO (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):xJJ z:=by
 have h:=pay ⟨2484180,2484180,-1136420,205323,1129094,-1334277,-431085,28950,195023,1970673,62094,266309,-400170,1354225,0,0,66714⟩ ⟨by decide,by decide,by decide,qcJ⟩
 dsimp only [xJJ,holds,coords,xu5,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zUN (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):jC4 z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zjS (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):zBA z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xT2 (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):jyz z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem zW9:Rules53 .g 32 ⟨65146,65146,20,45,70,25,-2,0,10,-24144008,0,0,754621,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,W,O,V,U,d,P,N,I,R,S,x,o,j⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,Q,G,m,J,s,g⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨A,D,M,K⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩:=cost
  exact ZaL 14 A I F B h.q.hK C E;exact ZaL 15 A G I F B C E;exact ZaL 16 A G I F B C E;exact ZaL 18 F A N G h.q.hr C B E;exact ZaL 17 F C B A J P O E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I f hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,S,J,Q,P,n,M,R,U,N,O,m,j,W⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.2
  have E:=h.q.hi
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨A,D⟩|⟨A,D⟩|⟨A,D,K⟩|⟨A,D,K⟩|⟨A,D⟩:=cost
  exact ZbG 18 h.so h.b0 F B M J her E I C;exact ZbG 17 A h.so F h.b0 B J her E I C;exact ZbG 22 A ef F h.b0 B J her E I C;exact ZbG 20 F A B hw J her E I C;exact ZbG 21 F A B hw J her E I C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain C|C:=h.step K
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩:=eqn;exact ZbG 19 P hk hs J I A D K B;exact ZbG 19 P hk hs J I A D K B;exact ZbG 19 P hk hs J I A D K B;exact ZbG 19 P hk hs J I A D K B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZbG 23 Q hk hs J I A D C B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,n,m,P,d,o,g,Q,R,ay,j,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have D:=h.q.he.2
  have E:=h.q.hi
  have J:=h.q.hc
  have N:=h.b0
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩:=h.bucket O
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩:=one;exact Zaa 6 A h.q.ha C B f h.q.hv.2 hw N O;exact Zaa 13 A h.q.ha C B f h.q.hv.2 hw N O;exact ZsP 11 f J P la B C hw N A O D;exact ZsP 8 f C la B P J N A E O D;exact ZsP 9 f C la B P J N A E O D;exact ZsP 10 f C la B P J N A E O D;exact Zrk 27 J C P B S Q R A E O D;obtain ⟨U,W⟩|U:=se F C;simp only at W;exact Zdf 0 J C P B S Q R A E O D;exact Zdf 1 J U P B S Q R A E O D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 24 Q R la B S P M N A E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 26 Q R la B S P j N A E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrk 25 Q R la B S P M N A E F D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wjy (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):wpO z:=by
 have h:=pay ⟨65146,65146,20,45,70,25,-2,0,10,-24144008,0,0,754621,0,0,0,0⟩ ⟨by decide,by decide,by decide,zW9⟩
 dsimp only [wpO,holds,coords,wqf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zY4:uAos .skip 32 ⟨123466465,100855794,-197194099,45221385,54120302,-97852522,-28654159,-372254,30547724,115579012,0,13105296,-29156200,6402744,4890961,0,0⟩ 0 3201370:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,S,d,m,x,av,uk,ur,g,yn,R,ay,cm,rb⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.q.hc
  have D:=h.cz
  have F:=h.q.hi
  have I:=h.limit
  have N:=h.q.he.1
  have P:=h.q.hL
  have Q:=h.bi
  have U:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,J,K,n,j,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  obtain ⟨A,G,s,o⟩|⟨A,G⟩|⟨A,G⟩|⟨A,G⟩|⟨A,G⟩:=cost
  ·have O:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain E|⟨E,W,YD,YC,YB,YA⟩:=h.vCases
   ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
    ·exact ZaK 4 h.q.hs D M O A K g S Q F G B C E
    ·obtain V|V:=ubS h.q.hp (by decide) (0)
     ·exact ZaK 1 D O J A K l I M R G B C Q F E
     ·exact ZaK 3 D d A O m h.so I R h.b0 G C V h.q.he.2 F E
   ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
    ·exact ZaK 2 D M O G B C Q A J S f n F E
    ·exact Zac 3 R M W
  ·have O:-64<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain E|⟨E,W⟩|E:=h.noGPay
   ·exact Zla 23 E Q A K h.q.ha R J N P U O D B S C
   ·exact Zla 26 U I A K J R N O P D E C Q F S
   ·exact Zla 25 U I A K J R N O P D B C Q F S
  ·have O:-64<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zla 27 U I A K J R N O P D B C Q F S
  ·have O:-64<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact ZaK 0 U I A K J R N O P D B C Q F S
  ·have O:-64<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain E|E:=ubS h.q.hp (by decide) (3)
   ·exact Zai 3 h.q.hv.1 A j f E
   ·exact Zla 24 x A m I h.so E f n R P O D Q C F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 I N hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,U,j,Q,P,V,m,f,n,W,M,x,O,s⟩:=h.basics
  have B:=h.q.hv.2
  have D:=h.q.hi
  have E:=h.q.hL
  have F:=h.limit
  have S:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  have K:-64<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩|⟨A,C,R⟩|⟨A,C⟩:=cost
  obtain J|J:=hf;exact Zog 16 P A Q h.so F M h.b0 E K S N O B J D I;exact Zog 23 A h.so J M K E S N V B h.b0 h.pay.pole.1 D O U I;exact Zog 13 P A Q h.so F M O I h.b0 E K S her N B D;exact Zog 22 h.b0 P ef h.so Q F M O I K E S her N B D;exact Zog 14 P Q F M O I K E S A h.bi hw her N B D;exact Zog 15 P Q F M O I K E S A h.bi hw her N B D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,l,n,f,o,uk,d,ue,g,U,ay,x,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have I:=h.q.hc
  have J:=h.q.hv.2
  have O:=h.so
  have P:=h.cz
  have Q:=h.b0
  have R:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain F|F:=h.step V
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 F;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨C,N⟩,K⟩|⟨⟨C,N,m,s⟩,K⟩|⟨⟨C,N,m,s⟩,K⟩|⟨⟨C,N,m⟩,K⟩:=wms eqn lo eqn3 ud (by decide);obtain E|E:=nu;exact Zqg 13 E hk O U K P hL S o J Q A C I B V j;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (48);exact Zqg 12 Q W O hs hL K P S E B A I C f j V;exact Zog 6 hk O Q hL K P A I R f W U F S h.q.he.2 B;obtain E|E:=nu;exact Zqg 14 E hk O U K P N S o J Q A C I B V j;exact Zqg 9 f hk n O R U Q N K P S I E C J V B
  obtain E|E:=nu;exact Zqg 15 E hk O U K P N S o J Q A C I B V j;exact Zqg 10 f hk n O R U Q N K P S I E C J V B;exact Zog 7 hk O R U Q S rv d n C K P A I F B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have K:=rest3 (by omega);norm_num[urn,urj] at K;obtain C|C:=nu;exact Zqg 8 hk lmu C O U o rv S h.q.he.2 K Q P A j x F B;exact Zqg 11 f hk n O R U lmu C S rv J Q K P x F B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,d,uk,ur,ue,yn,U,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hv.2
  have K:=h.cz
  have M:=h.q.hL
  have Q:=high.w2
  have R:=h.so
  have S:=h.b0
  have f:=h.bi
  have o:=h.q.hv.1
  have s:=h.q.he.1
  have YC:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩:=h.bucket hg
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   obtain ⟨B,J,j,YE⟩|⟨B,J,j⟩|⟨B,J,j⟩|⟨B,J⟩|⟨B,J,j,YE⟩|⟨B,J,j⟩|⟨B,J,j,_⟩|⟨B,J⟩:=one
   ·have O:-64<=yJ:=by clear*-jm B;omega
    exact Zaa 6 o h.q.ha B A R I hw S hg
   ·have O:-64<=yJ:=by clear*-jm B;omega
    exact Zaa 13 o h.q.ha B A R I hw S hg
   ·have O:-64<=yJ:=by clear*-jm B;omega
    exact Zog 19 hw m R B A U J O K C F d o S hg un
   ·have O:-64<=yJ:=by clear*-jm B;omega
    exact Zog 2 B R A U O M K m d I S C F E hg un
   ·have O:-32<=yJ:=by clear*-jm B;omega
    exact Zog 3 B R A U O K J m d I S C F E hg un
   ·have O:32<=yJ:=by clear*-jm B;omega
    obtain P|P:=ubS h.q.hp (by decide) (11)
    ·obtain N|N:=step53 i (0)
     ·exact Zog 4 B la P A U O M K d o x F un S hg N
     ·obtain n|n:=ubS h.q.hp (by decide) (10)
      ·exact Zah 22 h.q.he.2 B R S A n I h.q.ha o hg
      ·exact Zog 12 d B x A R U S O M K D F n m I N
    ·obtain N|⟨N,V,YA,l,YD,YF⟩:=h.vCases
     ·exact Zog 11 d B x A R U S O M K D F E P s N
     ·exact Zog 25 U O M B A P m I K C F f YF V D E
   ·have O:-64<=yJ:=by clear*-jm B;omega
    obtain P|⟨P,YB,YK,YJ,YI,YG⟩:=h.vCases
    ·obtain ⟨N,V⟩|⟨N,V,YA,l⟩|⟨N,V,YA,l⟩|⟨N,V,YA,l,YD⟩|⟨N,V,YA,l,YD⟩:=h.ubv high
     ·exact Zog 26 Q d B A lm U O K J N F f E s D P
     ·exact Zog 9 A N x B V Q U s O K J F f P E D
     ·exact ZmM 0 N x U O K J B A lm h.q.ha V F f E D P
     ·exact ZmM 1 N V x B A lm U O K J F f m s D P
     ·obtain n|n:=ubS h.q.hp (by decide) (11)
      ·exact ZmM 2 N V x B f A lm n m U O K J F D P
      ·exact Zog 27 N x U A O K J B f YC E F n s D P
    ·exact Zog 8 A B Q U O K J C YB F f m YG E D P
   ·have O:-64<=yJ:=by clear*-jm B;omega
    obtain ⟨P,YB⟩|P:=se D B
    ·simp only at YB
     exact Zog 17 uv YC x A B Q U O M K F m I f D E
    ·exact Zog 18 uv YC x A P Q U O M K F m I f D E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   obtain g|⟨g,YH⟩|g:=hb2 D
   ·exact Zog 24 g R A U O M K m d I S C E W un D
   ·exact Zog 5 g R A U O K YH m d I S C E W un D
   ·exact Zog 10 R uv YC x A g Q m U M O K W D f E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   exact Zog 20 S A R Q lm d m U O M K C un cm D E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   exact Zog 21 S A R Q lm d m U cm O M K C un W E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zhr (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 32 d C E -> 0<=T0 32 z d+C*z.mix+E*J):qHl z:=by
 have h:=pay ⟨123466465,100855794,-197194099,45221385,54120302,-97852522,-28654159,-372254,30547724,115579012,0,13105296,-29156200,6402744,4890961,0,0⟩ (0) (3201370) ⟨by decide,by decide,by decide,zY4⟩
 dsimp only [qHl,holds,coords,zQK,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3201370:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qcO:JRulesB72 .z .skip 32 ⟨201711089,100855794,-197194099,44644284,54697403,-97852522,-8768961,-372254,32564126,146808376,0,21465240,-50195817,0,6953599,636422,730746⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,S,d,j,x,av,g,ur,ue,yn,P,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have G:=h.limit
  have O:=h.bi
  have W:=h.q.hX
  have f:=h.q.hL
  have s:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,K,M,n,U,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨D,C,J,I⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩:=cost
  obtain N|⟨N,V,YC,YB,YA,l⟩:=h.vCases;obtain R|R:=ubS h.q.hp (by decide) (0);obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcu 2 h.so Q K D M m J I C F B O E N;exact Zcu 1 K D M m G Q P J I C F B O E N;exact Zcu 0 D h.so G P J I j d C F R h.q.he.2 O E N;exact Zcu 4 P V J I C D F B K S o n N O E;exact Zcu 5 hz.hw G D M K P W s C f F B O E S;exact Zcu 6 hz.hw G D M K P W s C f F B O E S;exact Zcu 7 hz.hw G D M K P W s C f F B O E S;exact Zcu 3 x G C j g D U n o P W f F O E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 U O hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,V,n,S,R,W,o,m,s,j,N,g,P,d⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have J:=h.limit
  have M:=h.pay.pole.1
  have Q:=h.bi
  have f:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩:=cost
  obtain I|I:=hf;exact Znw 1 h.so C J N E S R F P h.q.hK I Q U O h.q.he.2 D;exact Znw 6 B C h.so I N E F W O h.q.he.1 M P Q D V U;obtain I|I:=hf;exact ZlA 15 B h.so J N E C S R F P O I f Q D U;exact ZlA 14 B h.so I N E C F W O h.q.he.1 M P Q D V U;exact Znw 5 B K h.so J N E F P gr her O R S M Q D;exact Znw 20 J N E K S R F B P gr hw her O f Q D;exact Znw 19 J N E C S R F B P gr hw her O f Q D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,d,W,m,j,g,n,l,x,S,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hi
  have F:=h.q.he.1
  have J:=h.pay.pole.1
  have K:=h.q.hc
  have O:=h.so
  have P:=h.bi
  have R:=h.limit
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step V
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,I⟩|⟨B,I,N,Q⟩|⟨B,I,N,Q⟩|⟨B,I,N⟩:=eqn
  have lh:=(logs rfl E).1 hL;obtain D|D:=nu;exact Zqf 14 D hk O S hX I j U F B lh J V K P C f;exact Zqf 9 hk O R S hX I W m lh K D B U s P C V;obtain D|D:=nu;exact Zqf 15 D hk O S N Q j U F B I J V K P C f;exact Zqf 10 hk O R S N Q W m I K D B U s P C V;obtain D|D:=nu;exact Zqf 16 D hk O S N Q j U F B I J V K P C f;exact Zqf 11 hk O R S N Q W m I K D B U s P C V
  have lz:=(logs rfl E).2 B;exact ZlA 20 hk O R S I N W n rv U lz K F P C E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact Zqf 13 hs B O S y lmu xmu hX j U F J o P C f E;exact Zqf 12 hk O R S xmu y W n lmu B rv U F o E P C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,g,uk,ur,ue,yn,f,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hX
  have J:=h.pay.pole.1
  have K:=h.q.hL
  have M:=h.q.he.1
  have O:=h.bi
  have R:=high.w2
  have W:=h.q.hv.1
  have n:=h.so
  have YB:=h.q.ha
  have YC:=h.q.hv.2
  have YD:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,YA⟩|⟨E,YA⟩|⟨E,YA⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,Q,P,YE⟩|⟨D,Q,P⟩|⟨D,Q,P⟩|⟨D,Q⟩|⟨D,Q,P,YE⟩|⟨D,Q,P⟩|⟨D,Q,P,_⟩|⟨D,Q⟩:=one
  have lz:=(logs rfl E).1 Q;exact Zaa 6 W YB D B n YC hw h.b0 hg;exact Zaa 13 W YB D B n YC hw h.b0 hg
  have lz:=(logs rfl E).1 Q;exact ZlA 23 B la n o D hw I f P lz J F g hg un W;obtain S|S:=ubS h.q.hp (by decide) (14);exact Znw 2 C h.b0 la D B S f I Q K F J g W un hg;exact ZlA 16 D B n I f Q s uv K S o YC F O E C
  have lz:=(logs rfl E).1 Q;exact ZlA 17 D n B f P YE g o M lz J hg F O C un;obtain S|⟨S,j,YK,YH,YJ,YG⟩:=h.vCases;obtain N|N:=ubS h.q.hp (by decide) (11);obtain U|U:=ubS h.q.hp (by decide) (10);exact Zah 22 YD D n h.b0 B U YC YB W hg;exact Znw 3 C h.b0 la D B N f Q P K F s g W un hg;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Znw 4 Q P s g K D F B U ay O C N M E S;exact ZlA 18 D n B g s f Q P K F O C E N M S;obtain N|N:=ubS h.q.hp (by decide) (11);exact Zal 1 YD D YH B N j hg
  exact Znw 12 f Q P K D B N o S F J j YG O E C
  have lz:=(logs rfl E).1 Q;obtain S|⟨S,j,YK,YH,YJ,YG⟩:=h.vCases;obtain ⟨N,V⟩|⟨N,V,m,l⟩|⟨N,V,m,l⟩|⟨N,V,m,l,YF⟩|⟨N,V,m,l,YF⟩:=h.ubv high;exact Znw 16 R D g B d I f P lz N F O C M E S;obtain U|U:=ubS h.q.hp (by decide) (10);exact Znw 15 f I P s N lz D R W O d hg F U YD YB;exact ZlA 21 B D V f I P s N lz F U M O C E S;exact Znw 14 f I P s N lz D B d YB V F E O C S;exact Znw 9 V D B d I f P s N lz F O o E M S;exact Znw 9 V D B d I f P s N lz F O o E M S;exact ZlA 22 B D R I f P j lz J F o E S YG O C
  obtain ⟨S,j⟩|S:=se E D;simp only at j;obtain ⟨N,V⟩|⟨N,V,m,l⟩|⟨N,V,m,l⟩|⟨N,V,m,l,YF⟩|⟨N,V,m,l,YF⟩:=h.ubv high;exact ZlA 25 B D R d g uv o f I j K F N E O C;exact ZlA 24 B V D R I f j s N o K F M O C E;obtain U|⟨U,YI,YQ,YP,YO,YN⟩:=h.vCases;exact Znw 13 f I j s N K D B d YB V F E O C U;exact Zag 9 YD m R C YI U;obtain U|U:=ubS h.q.hp (by decide) (11);exact ZlA 26 B m D O o d V U f I j s N K E F;exact Znw 11 m B D high.w5 U o f I j s N K F O E C;exact Znw 10 V m D B d o I f j s N K F E O C
  exact ZlA 27 d s g B S R I f Q K F o M O C E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Znw 17 R n B d g o f I y K J un YA E O C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain x|⟨x,YM,YL⟩|x:=hb3 E;exact Znw 7 x n B f I y K g o M J cm O C un E;exact ZlA 19 x n R d g o f y YL cm E YM un J O C;exact Znw 0 d s g B x R I f y K o M cm E O C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain x|x:=ubV hb0 (by decide) (26);exact Znw 18 R n B d g o f I y K E J un YA O C;exact Znw 8 x cm d n R f I y g s K o M J O C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zTB (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):xH2 z:=by
 have h:=pay ⟨201711089,100855794,-197194099,44644284,54697403,-97852522,-8768961,-372254,32564126,146808376,0,21465240,-50195817,0,6953599,636422,730746⟩ (0) (0) ⟨by decide,by decide,by decide,qcO⟩
 dsimp only [xH2,holds,coords,qmD,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qhk:JRulesB72 .z .skip 1024 ⟨4000000500,4000000500,-3999999980,731563495,2546254167,-3277817522,218838687,0,2180425726,4000000010,54709673,404789421,-2180425596,4000000002,363404287,0,0⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,um,V,uv,j,g,d,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.pay.pos
  have M:=h.q.he.2
  have O:=h.pay.pole.1
  have R:=h.q.hv.1
  have W:=h.so
  have f:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,Q,S,x,m,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,K,YB,YA⟩|⟨B,K⟩|⟨B,K⟩|⟨B,K⟩|⟨B,K⟩:=cost
  obtain D|⟨D,G,N,P,YD,YC⟩:=h.vCases;obtain o|o:=ubS h.q.hp (by decide) (0);obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdb 9 h.q.hK B S Q l J D O K A C E I;exact ZtY 11 h.limit n ya B S Q l J D O K A C E I;exact Zdb 7 J B o M V g K A um C E I D;exact Zdb 6 J B O Q U x K A C E I s D;obtain D|⟨D,G⟩|D:=h.noGPay;exact Zae 11 h.q.he.1 B D az W hz.hw f h.q.hv.2 R;exact Zcz 21 G h.pay.floor j F B S d Q h.q.hr A s C R I;exact Zcz 23 d D B S ue Q j F O A s C R I
  exact Zua 0 rb h.pay.floor j B S U Q h.q.he.1 h.q.hr F A C R I;exact Zua 1 rb h.pay.floor j B S U Q h.q.he.1 h.q.hr F A C R I;obtain ⟨D,G⟩|⟨D,G⟩|⟨D,G,N,P⟩|⟨D,G,N,P⟩|⟨D,G,N,P⟩|⟨D,G,N,P⟩|⟨D,G,N,P⟩:=h.ucJ;exact Zcz 22 x G j U uv B g m J F A C E I;exact Zdb 8 x U W B m J f F V D A C E I;exact Zcz 24 B h.pay.floor N G W F U M f A V D C E I;exact Zcz 27 B P N G W U M f F A V D C E I;exact Zcz 24 B h.pay.floor N G W F U M f A V D C E I;exact Zcz 25 B P N G W F f U M V D A C I E
  exact Zcz 26 B P N G W F f A U M V D C E I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 F K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,V,W,J,I,O,Q,U,f,R,S,n,M,m⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hL
  have P:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩:=cost
  exact ZjH 25 P F gr h.pay.floor M O J Q I K her E A h.cz D;exact ZjI 22 h.so B P h.b0 E J I K her A M gr F D h.cz;exact ZjI 24 ef B P h.b0 E J I K her A h.cz M gr F D;exact ZjH 17 h.pay.floor O E J B A I hw K her gr M F h.cz D;exact ZjH 18 h.pay.floor O E J B A I hw K her gr M F h.cz D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,d,S,W,j,g,s,l,m,n,ay,x,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  have Q:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step R
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,K⟩|⟨D,K,V,o⟩|⟨D,K,V,o⟩|⟨D,K,V⟩:=eqn
  have lh:=(logs rfl I).1 hL;obtain F|F:=nu;exact ZgS 8 F hk O C j f B D lh Q P m n A E R J N;exact ZjH 19 O hk C U W S P B lh A F E J D N R;obtain F|F:=nu;exact ZgS 9 F hk O C j f B D K Q P m n A E R J N;exact ZjH 20 O hk C U W S P B K A F E J D N R;obtain F|F:=nu;exact ZgS 10 F hk O C j f B D K Q P m n A E R J N;exact ZjH 21 O hk C U W S P B K A F E J D N R
  have lz:=(logs rfl I).2 D;exact ZjI 23 O hk C P rv s S B lz A Q J E I N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zpc 10 C lmu D hs U j rv h.q.hr B A h.q.hK E f x N I;exact ZjH 22 O W hk S lmu D s U rv C P A E x I N
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hc
  have J:=h.pay.pos
  have K:=h.pay.pole.1
  have M:=h.q.hi
  have N:=h.cz
  have O:=h.q.hL
  have R:=high.w2
  have U:=h.b0
  have x:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,d⟩|⟨I,d⟩|⟨I,d⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,S,m,YF⟩|⟨D,S,m⟩|⟨D,S,m⟩|⟨D,S⟩|⟨D,S,m,YF⟩|⟨D,S,m⟩|⟨D,S,m,_⟩|⟨D,S⟩:=one
  have lz:=(logs rfl I).1 S;exact Zaa 11 C h.q.ha D B x h.q.hv.2 hw U hg;exact Zaa 18 C h.q.ha D B x h.q.hv.2 hw U hg
  have lz:=(logs rfl I).1 S;exact ZjH 23 g la x n D B hw J K lz A F U N hg C;exact Zpc 5 D la B J n yn ya un O K M A E U hg F N
  have lz:=(logs rfl I).1 S;obtain Q|Q:=ubS h.q.hp (by decide) (409);exact Zpc 8 x la D Q B J K lz n yn ya A C U F N hg;obtain ⟨P,YA⟩|P|⟨P,YA,YC,YE⟩|⟨P,YA,YC,YE⟩:=h.ueM high;exact ZjH 11 D x n B J I U lz P A g Q E F M N;exact ZjH 24 J D f B lz n A g Q E P F N I M;exact ZjH 10 D x B J g uv lz U f P A hg YA F M N;exact ZjH 15 B h.pay.floor YC D x lz f P A M F N U C hg h.q.he.2;obtain Q|Q:=ubS h.q.hp (by decide) (358);obtain P|P:=step53 i (0);exact Zpc 7 D la Q B J O K P n yn ya A C F U N hg
  obtain V|V:=ubS h.q.hp (by decide) (357);exact Zah 26 h.q.he.2 D x U B V h.q.hv.2 h.q.ha C hg;exact ZjH 12 D x f n B J O U V g C I A F N P;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpc 9 J D O f B n A g Q E P ay F N I M;exact Zpc 6 D x B J O f n g E U A M P ya hg F N
  have lz:=(logs rfl I).1 S;obtain ⟨Q,W⟩|⟨Q,W,YD,s⟩|⟨Q,W,YD,s⟩|⟨Q,W,YD,s,YI⟩|⟨Q,W,YD,s,YI⟩:=h.ubv high;exact ZpG 0 R W h.pay.floor D n B l g M lz A E F I N;exact Zpc 11 s D R l yn ya lz E f Q A M I F C N;exact ZjH 16 B s D R l W n lz f Q A M F I N;exact ZjH 26 W s D B l lz A g C f Q F E N I;exact ZjH 26 W s D B l lz A g C f Q F E N I;obtain ⟨Q,W⟩|Q:=se I D;simp only at W;obtain P|⟨P,YA,YC,YE,YJ,YH⟩:=h.vCases;obtain ⟨V,j⟩|⟨V,j,YB,o⟩|⟨V,j,YB,o⟩|⟨V,j,YB,o,YG⟩|⟨V,j,YB,o,YG⟩:=h.ubv high
  exact ZpG 1 R j h.pay.floor D n B l P M O A E F I N;exact Zpc 12 o D R l O yn ya E f V A M I F C N;exact Zpc 13 o D B l j O A M f yn ya V F I N P;exact ZjH 27 j o D B l O A g C f V F E N I;exact ZjH 27 j o D B l O A g C f V F E N I;exact ZjH 14 B h.pay.floor D R O K YA g A M I F N P YH;exact ZjH 13 B h.pay.floor n l Q R M C O K A E I F N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpG 2 R la B J n f K O A E C U M d I N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpG 3 R la B J n f K O A E C U M cm I N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpG 4 R la B J n f K I O A E C U M d N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzS (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 1024 d C E -> 0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):je6 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,731563495,2546254167,-3277817522,218838687,0,2180425726,4000000010,54709673,404789421,-2180425596,4000000002,363404287,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,qhk⟩
 dsimp only [je6,holds,coords,qOa,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zPF:Rules53 .p 1024 ⟨157709071,133235011,-245700226,60459015,62391223,-122850098,-39727615,0,18951987,190121014,0,16248159,-30163671,153171,1228145,2521983,2947544⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,m,uv,av,uk,ur,g,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hi
  have F:=h.pay.pole.1
  have G:=h.bi
  have I:=h.q.he.1
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.hX
  have O:=h.q.he.2
  have W:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,V,P,s,n,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,E,Q⟩|⟨B,C,E,Q,d⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C,E⟩|⟨B,C⟩:=cost
  obtain U|⟨U,l,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨R,N⟩|⟨R,N⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩:=h.ucJ;exact Zhe 3 h.q.hs f g B P K C E Q G D R A U;obtain x|x:=step53 i (0);exact Zhe 1 h.q.hs B P re K C E Q m f A G h.b0 U;exact Zhe 2 h.q.hs h.so B K C E Q m f A o h.q.hv.2 W x;exact ZaK 14 B N S P K C E Q m f A O G D U;exact ZaK 14 B N S P K C E Q m f A O G D U;exact ZaK 14 B N S P K C E Q m f A O G D U;exact ZaK 14 B N S P K C E Q m f A O G D U;exact ZaK 14 B N S P K C E Q m f A O G D U
  exact ZbQ 27 K C E Q F A G B V f o s D U;exact ZbQ 20 g V s P B Q C E d F A G D f;obtain U|⟨U,l⟩|U:=h.noGPay;exact Zae 11 I B U az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact ZbQ 21 I W B P V K J M C U A G D f;obtain ⟨R,N⟩|⟨R,N⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩:=h.ucJ;exact ZbQ 21 I W B P V K J M C R A G D f;exact ZaK 15 B N K J M C m A G h.limit V o D uv f;exact ZbQ 22 I W B P V K J M C m A G D f;exact ZbQ 22 I W B P V K J M C m A G D f;exact ZbQ 22 I W B P V K J M C m A G D f
  exact ZbQ 19 g B P V I K J M C m A G D f;exact ZbQ 19 g B P V I K J M C m A G D f;exact ZbQ 23 I W B P V C J M E F A G D f;exact ZbQ 24 I W B P V K J M C F A G D f;exact ZbQ 25 K J C E m F B A G n s o D O;exact Zhe 0 C J M E m F B A G n s o D O;exact ZbQ 26 K J M C m F B A G n s o D O
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,P,W,M,U,Q,f,V,j,R,S,o,K,n⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hX
  have O:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨C,B⟩|⟨C,B,D⟩|⟨C,B,D⟩|⟨C,B⟩:=ucN cost hp
  obtain I|I:=hf;exact ZmL 10 h.cz O F B h.so h.b0 M A h.q.hK K J h.q.hv.2 I N E;exact ZlB 18 C B h.so I h.cz O F h.b0 A K Q J h.q.he.1 E P N;exact ZmL 12 N B h.so K gr her J h.cz O F M A D h.b0 E;exact ZmL 15 ef C h.so K gr her J h.cz B F D M A h.b0 E;exact ZmL 11 h.cz O F B M A K gr C hw her h.bi J h.q.hv.2 E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,W,d,U,s,V,o,x,g,m,n,ay,f,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have E:=h.q.he.1
  have F:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.b0
  have j:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,I⟩|⟨D,I,K,Q⟩|⟨D,I,K,Q⟩|⟨D,I,K⟩:=eqn;obtain C|C:=nu;exact Zbq 24 C hs N O hL hX I P D F A V R E S B W;exact ZlB 14 O hL hX U A N hs I P F C D R j S B;obtain C|C:=nu;exact Zbq 25 C hs N O I K Q P D F A V R E S B W;exact ZlB 15 O I K U A N hs Q P F C D R j S B;obtain C|C:=nu;exact Zbq 26 C hs N O I K Q P D F A V R E S B W;exact ZlB 16 O I K U A N hs Q P F C D R j S B;obtain C|C:=nu;exact ZfU 26 O lmu xmu C J K N P V m n hs A F rv R E B
  exact ZmL 14 o N hs rv O D I U A K P F J E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zbq 27 D hs N O lmu y xmu hX P A f V R E B W J;exact ZlB 17 O lmu xmu U A N hs y P D f rv R E J B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have C:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hX
  have M:=h.cz
  have O:=h.q.hL
  have Q:=high.w2
  have S:=h.bi
  have V:=h.q.hv.1
  have W:=h.b0
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,d⟩|⟨K,d⟩|⟨K,d⟩:=h.bucket l
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,F,N,j⟩|⟨D,F,N⟩|⟨D,F,N⟩|⟨D,F⟩|⟨D,F,N,j⟩|⟨D,F,N⟩|⟨D,F,N,_⟩|⟨D,F⟩:=one;exact Zaa 11 V h.q.ha D A f h.q.hv.2 hw W l;exact Zaa 18 V h.q.ha D A f h.q.hv.2 hw W l;exact ZlB 7 A m f D hw M F J N B C W av n l V;exact ZmM 27 D f A M O J F C W B av m E l I n;obtain R|R:=ubS h.q.hp (by decide) (409);exact ZlB 11 m f D R A M F N j B C W av V l n;obtain ⟨P,U⟩|P|⟨P,U,x,g⟩|⟨P,U,x,g⟩:=h.ueM high;exact ZlB 0 D av A f M F N j R m E W K P C I
  exact ZlB 13 M F N j s B D C S A m R E P K I;exact ZlB 12 E D f A m M F N j s n C W l U I;exact ZlB 10 A x D f M F N j s n C I W V h.q.he.2 l;obtain R|R:=ubS h.q.hp (by decide) (358);obtain P|P:=step53 i (0);exact ZlB 1 D la A R M O F N B C av V W n P l;exact Zbq 19 V D f A m M O F N s B C W yn ya l P;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zbq 21 M O F N s B D C S A m R E P ay K I;exact Zbq 20 E D f A m M O F N s B C W P ya l I;obtain R|⟨R,YD,YK,YJ,YI,YH⟩:=h.vCases
  obtain ⟨P,U⟩|⟨P,U,x,g⟩|⟨P,U,x,g⟩|⟨P,U,x,g,YE⟩|⟨P,U,x,g,YE⟩:=h.ubv high;exact ZlB 21 Q av D A lm M F J N C P S I K E R;exact ZlB 2 A D U Q M F J N s n C E S I K R;exact Zbq 23 M F J N s n D A lm yn ya C S U I K R;exact ZlB 19 U D A lm M F J N s n C S m K E R;exact ZlB 19 U D A lm M F J N s n C S m K E R;exact ZlB 3 A D Q M F J N C B S YD YH m K I R;obtain ⟨R,YD⟩|R:=se K D;simp only at YD;obtain P|⟨P,U,x,g,YE,YG⟩:=h.vCases
  obtain ⟨YA,o⟩|⟨YA,o,YC,YB⟩|⟨YA,o,YC,YB⟩|⟨YA,o,YC,YB,YF⟩|⟨YA,o,YC,YB,YF⟩:=h.ubv high;exact ZlB 22 Q av D A lm M O J F C YA S I K E P;exact ZlB 8 A D o Q M O J F s n C E S I K P;exact Zbq 22 M O J F s n D A lm yn ya C S o I K P;exact ZlB 20 o D A lm M O J F s n C S m K E P;exact ZlB 20 o D A lm M O J F s n C S m K E P;exact ZlB 9 A D Q M O J F C B S U YG m K I P;exact ZmL 13 high.w5 R Q M O J s B F m h.q.hv.2 C S K I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlB 4 A f Q M O J y W B av n m d K E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlB 5 A f Q M O J y W B av n cm m K E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlB 6 A f Q M O cm J y W B av n m d E I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wzu (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):zll z:=by
 have h:=pay ⟨157709071,133235011,-245700226,60459015,62391223,-122850098,-39727615,0,18951987,190121014,0,16248159,-30163671,153171,1228145,2521983,2947544⟩ ⟨by decide,by decide,by decide,zPF⟩
 dsimp only [zll,holds,coords,zla,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qdt:Rules53 .f 64 ⟨216386233,130408842,-274474458,46753631,126500352,-85280668,-55608085,-18008313,23447747,124262970,0,53454418,-40997590,0,4883553,0,724828⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,S,o,n,l,av,d,ur,ue,g,P,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.limit
  have J:=h.q.hi
  have K:=h.bi
  have Q:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,M,N,s,U,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨E,B,x,I⟩|⟨E,B⟩|⟨tn71,B⟩:=cost
  obtain C|⟨C,O,m,j,f,V⟩:=h.vCases;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZdL 24 N G h.q.hs hz.hw M I B D K J A S C;obtain R|R:=ubS h.q.hp (by decide) (0);exact ZdL 23 h.so M E N R F K I B D A G P C;exact ZbR 2 o E n h.so I B F R h.q.he.2 D P K J C;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbR 1 G I B E M W D A K s J S C;exact Zac 3 P G O;obtain C|⟨C,O⟩|C:=h.noGPay;exact ZbR 3 F o n B C E hz.hw Q D P K W h.q.hv.2 h.q.hv.1
  exact ZdL 26 h.q.hr B E F N M Q K J D P C h.q.he.1 S;exact ZdL 25 h.q.hr B E F N M Q K J D A P h.q.he.1 S
  have tf:4*(k-r+w)<= -64:=(by omega);obtain C|⟨C,O,m,j,f,V⟩:=h.vCases;exact ZbR 0 B Q F tf D A P U K d W h.q.he.2 S C;exact ZdL 27 B Q tf W U s C D A P O K J V
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,O,P,M,D,V,I,N,Q,K,C,U,F,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  exact ZsQ 27 A h.so I D h.q.hL h.pay.pole.1 h.limit C F gr h.bi her E h.q.hv.2 h.q.hi;exact ZsQ 22 A h.q.hL ef hw h.pay.pole.1 h.limit C F gr D her E h.q.hv.2 h.bi h.q.hi
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,U,x,o,W,V,d,f,g,s,P,ay,j,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.hc
  have J:=h.so
  have K:=h.bi
  have O:=h.limit
  have m:=h.q.hv.2
  have n:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step R
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,E⟩|⟨B,E,S,N⟩|⟨B,E,S,N⟩|⟨B,E,S⟩:=eqn;obtain D|D:=nu;exact ZlC 6 D J hs E hL Q V U F A P B K C h.q.ha R;exact ZlC 3 E hL J hs F A O P W Q m K D B C R;obtain D|D:=nu;exact ZlC 7 D J hs N E Q V U F A P B K C h.q.ha R;exact ZlC 4 N E J hs F A O P W Q m K D B C R;obtain D|D:=nu;exact ZlC 8 D J hs N E Q V U F A P B K C h.q.ha R;exact ZlC 9 N E J hs F A O P W Q m K D B C R;exact ZsQ 26 S J hs O f rv Q n B F A P K C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact ZlC 10 h.q.hs y lmu B V J hs rv K C A U P j n I;exact ZlC 5 f o y lmu J hs B O rv Q n j I P K C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,o,uk,ur,ue,yn,U,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have E:=h.q.hc
  have J:=h.q.hi
  have M:=h.bi
  have O:=h.q.hL
  have P:=h.q.hv.1
  have Q:=h.q.he.1
  have R:=h.q.ha
  have S:=high.w2
  have V:=h.so
  have YB:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩:=h.bucket g
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,F,I,x⟩|⟨C,F,I⟩|⟨C,F,I⟩|⟨C,F⟩|⟨C,F,I,x⟩|⟨C,F,I⟩|⟨C,F,I,_⟩|⟨C,F⟩:=one;exact Zaa 7 P R C A V h.q.hv.2 hw h.b0 g;exact Zaa 14 P R C A V h.q.hv.2 hw h.b0 g;exact ZsQ 16 hw la j V C A I F B o U E R P g;exact ZsQ 18 la o j V C A F O B E R M U J g;obtain K|K:=ubS h.q.hp (by decide) (25);exact ZsQ 17 la V j C K A x o P F B U E R g;exact ZsQ 21 Q o C m A V K j x D F U E M J;obtain K|K:=ubS h.q.hp (by decide) (22);obtain N|N:=step53 i (0)
  exact ZsQ 7 C la A K I O E B U o P h.b0 un N g;exact ZsQ 13 V o m la C A I O E j P R U g N;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsQ 15 o m I O C E A j K Q M N ay D J;exact ZsQ 14 o C N m A V j K I O D E U M J;obtain K|⟨K,d,YH,YG,YF,YD⟩:=h.vCases;obtain ⟨N,f⟩|⟨N,f,YA,l⟩|⟨N,f,YA,l⟩|⟨N,f,YA,l,YC⟩|⟨N,f,YA,l,YC⟩:=h.ubv high;exact ZjK 0 S o C A lm I M j F U N E Q D K;obtain n|n:=ubS h.q.hp (by decide) (21);exact ZsQ 9 A lm N m C n S M I F R E P U D
  exact ZsQ 12 A N m C f I F E U n Q M J D K;obtain n|n:=ubS h.q.hp (by decide) (21);exact ZjK 1 N f m C M lm n A I F E U R D K;exact ZjK 2 N m I F C E U A YB n f M J D K;exact ZjK 3 N f m C A lm I F U E M j Q D K;exact ZjK 3 N f m C A lm I F U E M j Q D K;exact ZsQ 8 A C S I F B U E j d YD M J D K;obtain ⟨K,d⟩|K:=se D C;simp only at d;exact ZsQ 23 YB A C S d O j uv m B U E M J D;exact ZsQ 24 YB A K S F O j uv m B U E M J D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain s|⟨s,YE⟩|s:=hb2 D;exact ZsQ 20 la o j V s A y O B R M U W J D;exact ZsQ 19 la o j V s A y YE B R M U W J D;exact ZsQ 25 YB A s S y O j uv m B U W D M J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsQ 11 A V S y o m B O M J P U cm D Q
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsQ 10 A V S lm o D y O m B U M J W Q
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBF (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):qRZ z:=by
 have h:=pay ⟨216386233,130408842,-274474458,46753631,126500352,-85280668,-55608085,-18008313,23447747,124262970,0,53454418,-40997590,0,4883553,0,724828⟩ ⟨by decide,by decide,by decide,qdt⟩
 dsimp only [qRZ,holds,coords,qGz,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qab:Rules53 .f 256 ⟨48460301,4988350,-98951796,22731854,26744169,-49475883,-8732230,7994089,12183109,93963976,0,1011851,-19506515,0,1362304,0,468580⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,j,uv,av,uk,ur,ue,f,ya,x,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pole.1
  have E:=h.bi
  have F:=h.q.hv.1
  have J:=h.q.hv.2
  have P:=h.q.hr
  have Q:=h.q.hi
  have R:=h.q.hL
  have s:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,O,S,l,YA,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨C,B,YC,K⟩|⟨C,B⟩|⟨tn71,B⟩:=cost
  obtain M|⟨M,g,YF,YE,YB,YD⟩:=h.vCases;obtain ⟨G,I⟩|⟨G,I⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩:=h.ucJ;exact Zcl 3 C f h.so S E W O K B A F n G;obtain V|V:=ubS h.q.hp (by decide) (0);obtain d|d:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain m|m:=step53 i (0);exact Zcl 15 P G f C S re j K B A E m M;obtain o|o:=step53 k (-1);exact Zcl 17 K B x I A D h.so uk W J C P F o;exact Zcl 9 f K C O P B A W J D o E m;obtain m|m:=step53 i (0);obtain o|o:=step53 e (0)
  exact Zab 14 h.limit d ya m V o;exact Zcl 22 G o d C S re j K B A E m M;exact Zcl 4 C d h.so K B A O W F P E m D;exact Zcl 8 h.so G j I C K B V W E J x A M;exact Zcl 5 C G j I N S K B W E Q x A M;exact Zcl 6 C G j I N S K B E W h.q.he.2 x A M;exact Zcl 5 C G j I N S K B W E Q x A M;exact Zcl 5 C G j I N S K B W E Q x A M;exact Zcl 5 C G j I N S K B W E Q x A M;obtain ⟨G,I⟩|⟨G,I⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩:=h.ucJ;exact yk 8 YB G;exact Zcl 20 I C K B E Q f A O s D g M n
  exact Zcl 10 f K C O n B W l E Q A D M;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcl 16 K N O W l E Q B f A g D n M;exact Zac 3 ya V g;exact Zcl 10 f K C O n B W l E Q A D M;exact Zcl 10 f K C O n B W l E Q A D M;exact Zcl 10 f K C O n B W l E Q A D M;obtain M|⟨M,g⟩|M:=h.noGPay;exact Zaq 5 s C M az h.so hz.hw h.b0 J F;exact Zcl 11 f B C O S P W R A E J F M;obtain ⟨G,I⟩|⟨G,I⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩:=h.ucJ;exact Zcl 12 f B C O S P R A E W s F G
  obtain V|V:=step53 p (2083);exact Zcl 18 C B I R h.limit O W E J x A uv j n;exact Zcl 19 C B I R h.limit E W O s x A uv j n;exact Zcl 21 hz.hw f B C S O W E R A s j n;exact Zcl 13 P f B C S O R A E J F j n;exact Zcl 13 P f B C S O R A E J F j n;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcl 13 P f B C S O R A E J F j n;exact Zcl 14 P V B C S O R A E J F j n;exact Zcl 13 P f B C S O R A E J F j n
  have tf:4*(k-r+w)<= -256:=(by omega);obtain M|M:=ubS h.q.hp (by decide) (31);exact Zai 0 F tf YA W M;exact Zcl 7 h.so uk f j B M YA l W R E Q A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,O,R,K,W,S,f,N,Q,P,J,m⟩:=h.basics
  have B:=h.pay.pole.1
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,A⟩|⟨C,A⟩:=cost
  obtain M|M:=hf;obtain D|D:=more (by omega);exact ZlD 2 h.so A D E N K h.q.ha M h.bi I h.q.hv.1 h.q.he.1 B J F;exact ZlD 12 C A D h.so E K I h.q.hv.2 h.bi h.q.hi O P B J F;obtain D|D:=more (by omega);exact ZlD 3 h.so A C D E K h.bi I h.q.hv.1 N h.q.ha h.q.he.1 B J F;exact ZlD 12 C A D h.so E K I h.q.hv.2 h.bi h.q.hi O P B J F;exact ZlD 9 K P C h.so N O A E J I her gr F h.bi h.q.hi
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V O hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,R,j,W,g,n,l,P,x,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hc
  have F:=h.q.he.1
  have I:=h.so
  have J:=h.bi
  have N:=h.q.hi
  have U:=h.q.hv.2
  have s:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=s;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain D|D:=h.step V
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,K⟩|⟨C,K,S,Q⟩|⟨C,K,S,Q⟩|⟨C,K,S⟩:=eqn;obtain B|B:=nu;exact ZqY 8 B hk I K hL C E J O W P h.q.ha R A F V;exact ZqY 3 j hk P I R K hL E O U B J N C V;obtain B|B:=nu;exact ZqY 9 B hk I Q K C E J O W P h.q.ha R A F V;exact ZqY 4 j hk P I R Q K E O U B J N C V;obtain B|B:=nu;exact ZqY 10 B hk I Q K C E J O W P h.q.ha R A F V;exact ZqY 5 j hk P I R Q K E O U B J N C V;obtain B|B:=nu;exact ZqY 1 hk lmu B I P W O F S n s D E J N A
  exact Zil 24 hk P I S C O l n s E J N A D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZqY 6 rv y lmu C hs I h.q.hK P W J O F d m A D;obtain B|⟨B,o⟩:=uca nuq;exact ZqY 2 j hk P I R y lmu m C B D O U J N;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqY 11 g hk I P R y B C J O rv s m D F;exact ZqY 7 n hk I R y B o O rv m D h.limit f x J N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,o,uk,ur,ue,n,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have E:=h.q.hc
  have J:=h.q.hi
  have K:=h.q.hL
  have M:=h.bi
  have O:=h.q.ha
  have P:=h.pay.pole.1
  have R:=h.q.hv.1
  have S:=h.so
  have m:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have W:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,V⟩|⟨D,V⟩|⟨D,V⟩:=h.bucket g
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,F,YA⟩|⟨C,I,F⟩|⟨C,I,F⟩|⟨C,I⟩|⟨C,I,F,YA⟩|⟨C,I,F⟩|⟨C,I,F,_⟩|⟨C,I⟩:=one;exact Zaa 9 R O C A S h.q.hv.2 hw h.b0 g;exact Zaa 16 R O C A S h.q.hv.2 hw h.b0 g;exact ZlD 0 S o hw j la C A W F I n E O g R;exact Zil 18 C S A I K E M W o n O j P B g;exact Zil 19 C S A YA I E M W o n O j P B g;obtain N|N:=ubS h.q.hp (by decide) (89);exact ZlD 1 S o j la C W A N F K n E O R g;obtain ⟨Q,s⟩|Q|⟨Q,s,YC,YE⟩|⟨Q,s,YC,YE⟩:=h.ueM high
  exact Zil 20 C S A o F K E ay D N W B M J Q;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZlD 7 o j F K n C E A N W B M Q D J;exact Zac 4 ya f Q;obtain f|⟨f,YF,YL,YK,YJ,YI⟩:=h.vCases;obtain YB|YB:=ubS h.q.hp (by decide) (90);exact Zil 22 C Q j S M W YB A F K R ay E g s;exact Zil 21 C Q S A j F K ay M W E D YB B f;exact yk 5 s YF;exact Zil 26 A Q j YC C S F K ay E M h.b0 h.q.he.2 R g;obtain ⟨N,U⟩|⟨N,U,l,YD⟩|⟨N,U,l,YD⟩|⟨N,U,l,YD,YG⟩|⟨N,U,l,YD,YG⟩:=h.ubv high
  exact ZlD 13 m C o A d W F n I E ay M J N D;exact Zil 25 A N j n U C m F I M W R E B D;obtain Q|⟨Q,s,YC,YE,YN,YM⟩:=h.vCases;obtain f|f:=ubS h.q.hp (by decide) (85);exact Zil 27 d N j M U f C A F I E n O D Q;exact ZlD 14 N j F I A C high.w5 ay E M f U J D Q;exact Zag 9 h.q.he.2 l m J s Q;exact ZlD 15 N U j C A d F I W B ay E M J D;exact ZlD 15 N U j C A d F I W B ay E M J D;obtain ⟨N,U⟩|N:=se D C;simp only at U;exact ZlD 4 o d j n C A m M W J U K E B D;exact ZlD 5 o d j n N A m M W J I K E B D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain x|⟨x,YH⟩|x:=hb2 D;exact ZlD 8 o x j S A y K M W J n B O V D;exact Zil 23 x S A y YH M W o n O j P V B D;exact ZlD 6 o d j n x A m M W J y K B V D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlD 10 y K S A d n o O W B M J P cm D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlD 11 y K S A d D n o O W B M J P V
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zmg (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):zBw z:=by
 have h:=pay ⟨48460301,4988350,-98951796,22731854,26744169,-49475883,-8732230,7994089,12183109,93963976,0,1011851,-19506515,0,1362304,0,468580⟩ ⟨by decide,by decide,by decide,qab⟩
 dsimp only [zBw,holds,coords,zBr,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQA:Rules53 .f 256 ⟨88127448,88127448,-82842002,18795400,48511960,-53368435,-4486914,0,4000000010,250690627,1164114,22012492,-35578804,4000000002,2329413,0,875375⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,W,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hi
  have E:=h.q.hL
  have F:=h.cz
  have G:=h.q.hv.1
  have I:=h.q.he.1
  have K:=h.limit
  have O:=h.pay.pos
  have U:=h.q.he.2
  have o:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,M,J,kz,d,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨D,C,YA,R⟩|⟨D,C⟩|⟨tn71,C⟩:=cost
  obtain ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,j,n⟩|⟨N,Q,j,n⟩|⟨N,Q,j,n⟩|⟨N,Q,j,n⟩|⟨N,Q,j,n⟩:=h.ucJ;exact Zgt 10 D J M re R O C uk N B m A F;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zgt 11 h.q.hs D J M R O C G W B m A F;exact Zbs 7 R O C D J M K P ya G W B m A F;exact ZcH 6 D Q j J M x R O C W m B A F;exact ZcH 6 D Q j J M x R O C W m B A F;exact ZcH 6 D Q j J M x R O C W m B A F;exact ZcH 19 N j W n Q D J R x U C B A F;obtain P|P:=ubS h.q.hp (by decide) (0);exact Zab 21 U j P D Q
  exact ZcH 10 J n P D Q R kz uv W m C B A F;obtain N|⟨N,Q⟩|N:=h.noGPay;exact Zaq 5 I D N az h.so hz.hw h.b0 h.q.hv.2 G;exact ZcH 13 C Q N E av D J x M o I G A F;obtain ⟨P,f⟩|⟨P,f⟩|⟨P,f,s,V⟩|⟨P,f,s,V⟩|⟨P,f,s,V⟩|⟨P,f,s,V⟩|⟨P,f,s,V⟩:=h.ucJ;exact ZcH 13 C f P E av D J x M o I G A F;exact ZcH 12 D N C f K M x U E B W m A F;exact ZcH 8 M C V D K J hz.hw E G B W m A F;exact ZcH 16 C V E D J K M o G W B m A F;exact Zbs 8 P s W V C D J E I B yn ya G A F;obtain g|g:=step53 p (1316)
  obtain S|S|S|⟨S,l⟩|S|S|S:=h.zero67;exact yk 8 P S;exact gk 0 f S;exact ZcH 7 M C S D K J hz.hw E I B W m A F;exact ZcH 14 C l E D J M I K W m B o A F;exact ZcH 17 V S C E D J M W m I B o A F;exact ZcH 11 S C E K D J M I W m B o A F;exact ZcH 9 J S C K D M hz.hw E I B W m A F;exact ZcH 15 C V J K M G g E U W B m A F;exact ZcH 18 U x J C V D M K E W B m A F
  have tf:4*(k-r+w)<= -256:=(by omega);obtain N|N:=ubS h.q.hp (by decide) (31);exact Zai 0 G tf d x N;exact Zgt 12 uk W C O E N d kz x U B A F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,V,W,P,O,S,f,U,j,Q,R,o,K,n⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.he.1
  have F:=h.q.hi
  have I:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,A⟩|⟨C,A⟩:=cost
  obtain M|M:=hf;obtain D|D:=more (by omega);exact Zrs 4 h.so A D B I S N h.b0 Q R M F h.pay.pole.1 E h.cz K J;exact Znd 20 O C A D h.so P B I h.b0 N F E h.cz K J;obtain D|D:=more (by omega);exact Zrs 5 h.so A C D B I S h.q.hv.1 Q R F h.b0 h.pay.pole.1 E h.cz K J;exact Znd 20 O C A D h.so P B I h.b0 N F E h.cz K J;exact Znd 19 O C h.so P B A I h.b0 N gr E F h.cz K J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,d,j,m,V,g,n,l,W,f,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.b0
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩:=eqn;obtain E|E:=nu;exact ZdD 23 hs E N K A V x hL F P W f D B S C I O;exact Zoh 12 m hk N j A K hL P E F U D S C I O;obtain E|E:=nu;exact ZdD 24 hs E N Q A V x K F P W f D B S C I O;exact Zoh 13 m hk N j A Q K P E F U D S C I O;obtain E|E:=nu;exact ZdD 25 hs E N Q A V x K F P W f D B S C I O;exact Zoh 14 m hk N j A Q K P E F U D S C I O;obtain E|E:=nu
  exact Zrs 6 N h.q.hs lmu E hs V rv P R A j B J D C I O;exact Znd 21 R A F N P h.q.hK B n o U J C D I O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZdD 22 A y lmu N P F hs n V W f B o D C O s J;exact Zoh 6 y A lmu N P F n h.q.hr h.q.hK B U C D O s J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have C:=h.q.hc
  have D:=h.q.hi
  have J:=h.q.hv.1
  have K:=h.pay.pos
  have M:=h.cz
  have N:=h.q.hL
  have R:=h.pay.pole.1
  have V:=high.w2
  have m:=h.b0
  have YD:=h.so
  have YG:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YC⟩|⟨F,YC⟩|⟨F,YC⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,O,Q,YB⟩|⟨E,O,Q⟩|⟨E,O,Q⟩|⟨E,O⟩|⟨E,O,Q,YB⟩|⟨E,O,Q⟩|⟨E,O,Q,_⟩|⟨E,O⟩:=one;exact Zaa 9 J h.q.ha E A YD YG hw m hg;exact Zaa 16 J h.q.ha E A YD YG hw m hg;exact Zoh 15 la g j YD E A hw K Q O R m hg J C M;obtain P|P:=ubS h.q.hp (by decide) (115);exact Zrs 3 E la j A P K O N R g yn ya m J hg C M;exact Zoh 9 g E A YD n O K N m j F P D B C M;obtain P|P:=ubS h.q.hp (by decide) (102);exact ZkO 26 E la j A P YB K O R m g un hg J C M
  obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrs 8 g n K YB O E A I ay j F D P B C M;exact Zoh 10 g E A YD n YB K O m j F P D B C M;obtain P|P:=ubS h.q.hp (by decide) (89);exact Zoh 0 E la j A P Q K N R m g un hg J C M;obtain ⟨I,U⟩|I|⟨I,U,o,f⟩|⟨I,U,o,f⟩:=h.ueM high;exact ZkO 27 E YD g A Q K N F m j P I D B C M;exact Zoh 11 g n K Q N E A I j F D P B C M;obtain S|S:=ubS h.q.hp (by decide) (90);exact Zoh 1 E I n YD j A S Q K N m U J hg C M
  obtain x|x:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zrs 9 I n Q K N E A x ay j F S B D C M;exact Znd 18 E I YD n K Q N m F j S D B C M;exact Zoh 3 A I n h.pay.floor o E YD Q N D h.q.he.2 m J hg C M;obtain ⟨P,W⟩|⟨P,W,YF,d⟩|⟨P,W,YF,d⟩|⟨P,W,YF,d,YJ⟩|⟨P,W,YF,d,YJ⟩:=h.ubv high;exact Zoh 19 V W g E A s Q P O j D F B C M;obtain I|I:=ubS h.q.hp (by decide) (85);exact Zrs 7 j P n d E V A I Q O yn ya hg J C M;obtain ⟨S,YA⟩|S|⟨S,YA,YE,l⟩|⟨S,YA,YE,l⟩:=h.ueM high;exact yk 8 P S
  exact Zoh 26 P n Q d O E A S j F I B D C M;obtain x|x:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay x YA;exact Zoh 4 A P n l E W Q O I j F B D C M;exact Zoh 5 A P YE n l E W I j Q O F D C M;obtain I|I:=ubS h.q.hp (by decide) (85);obtain S|S:=step53 e (0);exact Zap 1 D s YF V W hg I S;exact Zoh 27 P n d Q O E V A s I D F S C M;obtain ⟨S,YA⟩|S|⟨S,YA,YE,l⟩|⟨S,YA,YE,l⟩:=h.ueM high;exact yk 8 P S;exact ZaC 26 D V W YF A I F S;exact Zoh 2 A P W n l E YE I j Q O F D C M
  obtain x|⟨x,YI,YN,YM,YL,YK⟩:=h.vCases;exact Zoh 25 P n Q l O A E high.w5 I F W D x C M;exact yk 5 YA YI;obtain I|I:=ubS h.q.hp (by decide) (85);exact Zak 24 J A W s I j YG hg;exact Zoh 24 P n Q d O E A s I j D F B C M;obtain I|I:=ubS h.q.hp (by decide) (85);exact Zak 24 J A W s I j YG hg;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 14 B A W I S ay F;exact Zoh 24 P n Q d O E A s I j D F B C M;obtain ⟨P,W⟩|P:=se F E;simp only at W
  obtain ⟨I,U⟩|⟨I,U,o,f⟩|⟨I,U,o,f⟩|⟨I,U,o,f,YH⟩|⟨I,U,o,f,YH⟩:=h.ubv high;exact Zoh 20 V U g E A s W I N j D F B C M;exact Zoh 22 I U n f A E V W N D J F B C M;exact Zoh 7 j high.w5 I n f s E V U W N F D C M;exact Zgz 0 I U n f E A s W N j J F B C M;exact Zgz 0 I U n f E A s W N j J F B C M;obtain ⟨I,U⟩|⟨I,U,o,f⟩|⟨I,U,o,f⟩|⟨I,U,o,f,YH⟩|⟨I,U,o,f,YH⟩:=h.ubv high;exact Zoh 21 V U g P A s O I N j D F B C M;exact Zoh 23 I U n f A P V O N D J F B C M;exact Zoh 8 j high.w5 I n f s P V U O N F D C M
  exact Zgz 1 I U n f P A s O N j J F B C M;exact Zgz 1 I U n f P A s O N j J F B C M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zoh 16 K y N la A s g un m R j D B M YC F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zoh 17 K y N la A s g un m R j D B M cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zoh 18 K y N la A s F g un m R j D B M YC
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQb (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):xx6 z:=by
 have h:=pay ⟨88127448,88127448,-82842002,18795400,48511960,-53368435,-4486914,0,4000000010,250690627,1164114,22012492,-35578804,4000000002,2329413,0,875375⟩ ⟨by decide,by decide,by decide,zQA⟩
 dsimp only [xx6,holds,coords,xxo,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zXz:Rules53 .p 256 ⟨6506038,500,-17174494,2367432,6219940,-8587232,-2267393,0,4000000010,17938750,188671,829903,-2871998,4000000002,96199,223275,302917⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.pay.pos
  have F:=h.q.hv.2
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.cz
  have N:=h.q.he.1
  have Q:=h.pay.pole.1
  have V:=h.q.hr
  have m:=h.limit
  have d:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,n,S,kz,l,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,O,U⟩|⟨B,C,O,U,YC⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩:=cost
  obtain P|⟨P,YB,YM,YL,YK,YJ⟩:=h.vCases;obtain ⟨M,R⟩|⟨M,R⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩:=h.ucJ;obtain s|s:=ubS h.modT (by decide) (0);exact Zip 20 S B n G uk o C E O U P s M A K;exact Zip 21 S B d G o n C E O U s D g A K;obtain s|s:=ubS h.q.hp (by decide) (0);obtain W|W:=step53 i (0);exact Zip 26 V B S re C E O U x M G P W A K;obtain YA|YA:=step53 k (-1);exact ZmW 0 C E O U Q uk d o F B V D YA A K;exact Zip 27 C E O U Q n B V o F G YA W A K
  exact Zip 19 B d S G o s C E O U x M P A K;exact Zik 0 d j R B S G o C E O U x M P A K;exact Zik 0 d j R B S G o C E O U x M P A K;exact Zik 0 d j R B S G o C E O U x M P A K;exact Zik 0 d j R B S G o C E O U x M P A K;exact Zik 2 j f B R d G o E C O U D x M A K;exact Zip 22 h.q.hi B n G o kz C E O U Q g P A K;exact ZmW 1 re S B d n o G C E O YC Q g A U;obtain P|⟨P,YB⟩|P:=h.noGPay;exact Zae 9 N B P az d hz.hw h.b0 F D;obtain M|⟨M,R⟩:=h.cash67;exact yk 6 P M;exact Zmo 21 R P I J B S V av yn ya C G o N D A K
  obtain ⟨M,R⟩|⟨M,R⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩:=h.ucJ;exact Zik 13 az R P av n B S I J C N G F D A K;exact Zpg 27 B P R I J m n G o F D C x g A K;exact Zik 7 I f J m B S V C x M N G F D A K;exact Zik 8 I f J C x B m S n o G F D g A K;exact Zik 5 I f J C B j S V o x M G F D A K;obtain s|⟨s,YD,YI,YH,YG,YF⟩:=h.vCases;obtain W|W|W|⟨W,YE⟩|W|W|W:=h.zero67;exact yk 8 M W;exact gk 0 R W;exact Zik 4 I W J m B S V C x M N G F D A K;exact Zik 3 I W J C x B M m S V o G F s A K
  exact Zik 15 f W I J C x M B S N V G F D A K;exact Zik 9 W I J C m B S N x M V G F D A K;exact Zik 10 W I J m C x M B hz.hw V o G F s A K;exact Zik 12 P f B I J C Q G F n N YD s g A K;exact Zik 6 I f B S m n G o F D J C x g A K;exact Zik 14 rb h.pay.floor az I J O B S n um G o N D A C;obtain P|⟨P,YB⟩|P:=h.noGPay;exact Zaq 10 N B P az d hz.hw h.b0 F D;exact Zik 1 YB I J h.pay.floor av C n B S V G o N D A K;exact Zik 11 P I J B S n N C av x Q G F D A K;exact Zip 24 h.q.hi uv x uk B l kz o G I E C O A K
  exact Zip 25 h.q.hi uv x uk B l kz o G I J E O A C;obtain P|P:=ubS h.q.hp (by decide) (63);exact Zai 9 D B l o P;exact Zip 23 h.q.hi C B P G o kz I J E uv x Q A K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,j,o,f,S,U,m,n,s,V,W,g,N,d⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hX
  have J:=h.q.he.1
  have O:=h.q.hi
  have P:=h.q.hL
  have Q:=h.cz
  have R:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨E,A⟩|⟨E,A,I⟩|⟨E,A,I⟩|⟨E,A⟩:=ucN cost hp
  obtain D|D:=hf;exact ZrZ 23 P F C A h.so m R D M O B S j Q N K;exact ZsR 21 E A h.so D U R M h.q.hv.1 P F C B V W J Q N K;obtain D|D:=hf;exact ZrZ 24 A h.so P f S R D M O F C I J Q N K;exact ZsR 22 A h.so D U R M h.q.hv.1 P F C I B V W J Q N K;obtain D|D:=hf;exact ZrZ 21 E h.so f S R D M O A F C I J Q N K;exact ZlE 3 E U D ef A F C I M J B R O gr Q N K;exact ZlE 21 P F h.pay.floor U A E S hw her M h.q.hv.2 B R O Q N K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,x,o,m,j,V,d,n,g,W,f,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have F:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,I⟩|⟨E,I,K,Q⟩|⟨E,I,K,Q⟩|⟨E,I,K⟩:=eqn;obtain D|D:=nu;exact Zpy 1 D N hs hL A hX I B E V P R S W f C U F O;exact ZlE 23 hL A N hs m D P R j o hX I C E U F O;obtain D|D:=nu;exact Zpy 2 D N hs I A K Q B E V P R S W f C U F O;exact ZlE 24 I A N hs m D P R j o K Q C E U F O;obtain D|D:=nu;exact Zpy 3 D N hs I A K Q B E V P R S W f C U F O;exact ZlE 25 I A N hs m D P R j o K Q C E U F O;obtain D|D:=nu
  exact ZsR 24 lmu xmu D V n A J K B N hs R C P h.q.hi h.q.hr F O;exact ZrZ 25 E A I K N hs R rv P n h.q.hi B x J F O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Zpy 4 E N hs lmu y xmu hX A B V P R S W f C O s J;exact ZsS 0 lmu A xmu y N hs R rv E n h.q.hr B P h.q.hi O s J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.pay.pos
  have I:=h.q.he.1
  have J:=h.pay.pole.1
  have K:=h.cz
  have N:=h.q.hL
  have Q:=h.q.hX
  have R:=h.bi
  have U:=h.q.hv.2
  have W:=high.w2
  have j:=h.so
  have o:=h.q.hi
  have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain M|⟨M,YA⟩|⟨M,YA⟩|⟨M,YA⟩:=h.bucket hg
  specialize one M;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,F,P,x⟩|⟨E,F,P⟩|⟨E,F,P⟩|⟨E,F⟩|⟨E,F,P,x⟩|⟨E,F,P⟩|⟨E,F,P,_⟩|⟨E,F⟩:=one;exact Zaa 9 B h.q.ha E A j U hw h.b0 hg;exact Zaa 16 B h.q.ha E A j U hw h.b0 hg;exact ZlE 14 j E av la A hw n F Q D P J h.b0 hg B C K;exact ZlE 15 j E la A av R n B N Q D F J hg I C K;obtain m|m:=ubS h.q.hp (by decide) (102);obtain O|O:=step53 i (0);exact ZlE 5 E la A m F D P x J h.b0 av B un O hg C K;obtain S|S:=ubS h.q.hp (by decide) (101)
  exact Zah 20 d E j h.b0 A S U h.q.ha B hg;exact ZlE 6 E l av A j F D P x M S n B R O C K;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsR 20 F D P x l av E A n m I R O ay o M C K;obtain S|⟨S,YB⟩:=h.cash67;exact ZsR 16 E j A F D P x R n o l S I O ya hg C K;obtain g|⟨g,YH,YG,YN,YM⟩:=h.uCases;exact ZsR 15 E j A F D P x S R n o I O ya hg g C K;exact ZlE 4 E j A F D P x S R uv n B YG I hg C K;obtain m|m:=ubS h.q.hp (by decide) (89)
  exact ZsR 17 E la n m A N D F P h.b0 J av yn ya B hg C K;obtain ⟨O,V⟩|O|⟨O,V,s,f⟩|⟨O,V,s,f⟩:=h.ueM high;obtain S|S:=ubS h.modT (by decide) (0);exact ZlE 7 E j A N D F P av R n B S I hg O C K;exact ZlE 9 E S av A j N D F P M m n I R o C K;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain g|⟨g,YH⟩:=h.cash67;exact ZlE 20 N D F P E l g A m n I R O M o C K;exact ZlE 19 N D F P E av g A n m I R O o M C K;exact Zac 4 ya S O;obtain S|S:=ubS h.q.hp (by decide) (90)
  exact ZlE 8 E j R n S A N D F P l O B hg V C K;exact ZrZ 22 E j N D F P l O S n I R M o C K;exact ZlE 11 A h.pay.floor s E j N F P l O U h.b0 d B hg C K;obtain m|⟨m,YE,YQ,YP,YO,YL⟩:=h.vCases;obtain ⟨O,V⟩|⟨O,V,s,f⟩|⟨O,V,s,f⟩|⟨O,V,s,f,YD⟩|⟨O,V,s,f,YD⟩:=h.ubv high;exact ZsS 2 W V h.pay.floor av E A lm F Q P R n U B M C K;exact ZlE 12 A f E V W F Q R n U P l O B M C K;exact ZsR 23 f E A lm yn ya F Q P l O R V d M m C K;exact ZlE 26 V f E A lm F Q P l O R n I B M C K
  exact ZlE 26 V f E A lm F Q P l O R n I B M C K;exact ZlE 10 A h.pay.floor E W F Q P J YE R n U M YL m C K;obtain ⟨m,YE⟩|m:=se M E;simp only at YE;obtain ⟨O,V⟩|⟨O,V,s,f⟩|⟨O,V,s,f⟩|⟨O,V,s,f,YD⟩|⟨O,V,s,f,YD⟩:=h.ubv high;obtain S|⟨S,YB⟩:=h.cash67;exact yk 6 O S;exact ZsS 3 W YB av E A lm O N Q F n I R o M C K;obtain S|⟨S,YB,YK,YJ,YI,YF⟩:=h.vCases;obtain g|g:=ubS h.q.hp (by decide) (84);exact Zaj 7 d lm g U B h.q.ha hg;obtain YC|YC:=step53 i (0);exact ZsR 18 A f E V N Q F l O I yn ya R YC M S C K
  exact ZlE 22 V f E A N Q F l O g n U R M YC C K;exact ZlE 13 A f E W N Q R n U F J YB YF M S C K;obtain S|⟨S,YB,YK,YJ,YI,YF⟩:=h.vCases;exact ZsR 19 N f E A lm yn ya Q F l O R V d M S C K;exact Zag 9 d s W o YB S;exact ZlE 27 V f E A lm N Q F l O R n I B M C K;exact ZlE 27 V f E A lm N Q F l O R n I B M C K;exact ZsS 1 W h.pay.floor av m A lm N Q F J R n U B M C K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlE 16 la j av A W N Q D y J R n I B K YA M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlE 17 la j av A W N Q D y J R n I B K cm M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlE 18 la j av A W N cm Q D y J R n I B K YA
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vgu (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):jwc z:=by
 have h:=pay ⟨6506038,500,-17174494,2367432,6219940,-8587232,-2267393,0,4000000010,17938750,188671,829903,-2871998,4000000002,96199,223275,302917⟩ ⟨by decide,by decide,by decide,zXz⟩
 dsimp only [jwc,holds,coords,jqm,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qrR:Rules53 .a 1024 ⟨25529238,25529238,-32126984,7459716,18511766,-25971342,1784587,0,4000000010,66910786,646011,4431917,-17443415,5734731,822004,0,943701⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pos
  have E:=h.q.hv.1
  have F:=h.cz
  have I:=h.q.hi
  have J:=h.q.hL
  have O:=h.q.he.2
  have R:=h.q.hv.2
  have U:=h.q.he.1
  have n:=h.q.hr
  have d:=h.limit
  have l:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,N,P,kz,YA,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,S,G⟩|⟨B,C,S,G,YC⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C,S⟩|⟨B,C⟩:=cost
  obtain ⟨K,Q⟩|⟨K,Q⟩|⟨K,Q,W,s⟩|⟨K,Q,W,s⟩|⟨K,Q,W,s⟩|⟨K,Q,W,s⟩|⟨K,Q,W,s⟩:=h.ucJ;obtain M|M:=ubS h.modT (by decide) (0);exact Zoi 4 D C G B N O F uk E M I K A;obtain o|o:=step53 i (0);exact Zoi 10 h.q.hK B P N D C G F M E h.bi h.b0 g A;exact Zoi 6 D C G B h.q.hK F N j M E g o A;obtain M|M:=ubS h.q.hp (by decide) (0);obtain o|o:=step53 i (0);exact Zoi 2 n B P N re D C G F f g h.bi h.b0 A;obtain YB|YB:=step53 k (-1);exact Zoi 5 D C G B j R F l uk YB n o A;exact Zoi 3 D C G B N j E F l YB n o A
  exact Zoi 0 h.so j B N M D C G h.b0 f F g I A;exact Zes 24 B Q W P N j D C G F f K I A;exact Zes 24 B Q W P N j D C G F f K I A;exact Zes 24 B Q W P N j D C G F f K I A;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zfw 0 W s Q B P C G j O I F f K A;exact Zby 24 B P Q j D C G F f K O I M ya A;exact Zfw 1 W s Q B P C G j E O F f K A;exact Zoi 1 h.b0 h.so B P N D C YC l G I E g A;obtain K|⟨K,Q⟩|K:=h.noGPay;exact Zae 11 U B K az h.so hz.hw h.b0 R E
  exact Zes 26 Q h.pay.floor J av C N B P U n F R E A;obtain ⟨M,m⟩|⟨M,m⟩|⟨M,m,x,V⟩|⟨M,m,x,V⟩|⟨M,m,x,V⟩|⟨M,m,x,V⟩|⟨M,m,x,V⟩:=h.ucJ;exact Zes 27 m K J C av N B P n U F R E A;exact Zes 25 B K m J C d j N O E F f g A;exact Zfw 8 V J B P U C d R n F f M E A;exact Zfw 4 K V B J C d I N O F f E g A;exact Zfw 7 V J C B x P j E re n F f M A;exact Zfw 2 K V B d N j I J C O F f g A;exact Zfw 3 K V B J d j N E C f O F g A;exact Zfw 5 rb h.pay.floor az J B P N U S um C R E A;exact Zfw 6 rb h.pay.floor az J B P N U C um F R E A
  exact Zoi 8 kz f B YA uk uv j D J S F I A;exact Zoi 7 kz f B YA uk uv j D J S C I A;exact Zoi 9 kz f B YA uk uv j D J C F I A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,j,V,P,U,Q,W,f,m,R,S,s,N,o⟩:=h.basics
  have B:=h.q.he.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have J:=h.q.hL
  have O:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨D,A⟩|⟨D,A,I⟩|⟨D,A,I⟩|⟨D,A⟩:=ucN cost hp
  obtain E|E:=hf;exact Zoj 21 h.pay.floor C Q J P W h.q.hK A O M B E F N K;exact ZsT 14 D h.so E Q M J C A F h.b0 O h.pay.pole.1 R S B N K;obtain E|E:=hf;exact ZsU 17 D h.so C J I h.b0 P U M E F O B N K;exact ZsT 15 A h.so E Q M J C I F h.b0 O h.pay.pole.1 R S B N K;exact ZsU 14 D h.so C A I h.b0 P O M B V gr F N K;obtain E|E:=ubS h.q.hp (by decide) (768);exact Zjl 2 J h.pay.floor Q A D O P M B V hw gr F N K;exact ZsU 18 D h.so C J A h.b0 P O U M E F B N K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,f,n,m,d,j,g,V,W,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩:=eqn;obtain E|E:=nu;exact ZsV 18 E hk O m S A hL K F D P N C V W U B I;exact Zoj 22 O hk A hL K P f E n S D N F B U I;obtain E|E:=nu;exact ZsV 19 E hk O m S A K Q F D P N C V W U B I;exact Zoj 23 O hk A K Q P f E n S D N F B U I;obtain E|E:=nu;exact ZsV 20 E hk O m S A K Q F D P N C V W U B I;exact Zoj 24 O hk A K Q P f E n S D N F B U I;obtain E|E:=nu
  exact ZsV 21 lmu E hs A R j h.q.hr V W h.q.hK N C S B J D I;exact ZsU 16 O hk rv j f A F R P C D N J B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZsV 17 A lmu y O F hs m V W P j D N C s B o J;exact Zoj 25 O hk A lmu y P F f j rv S D N B o J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.he.1
  have J:=h.cz
  have M:=h.pay.pos
  have N:=h.q.hL
  have P:=h.q.hi
  have R:=high.w2
  have S:=h.pay.pole.1
  have m:=h.b0
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,F,O,YD⟩|⟨E,F,O⟩|⟨E,F,O⟩|⟨E,F⟩|⟨E,F,O,YD⟩|⟨E,F,O⟩|⟨E,F,O,_⟩|⟨E,F⟩:=one;exact Zaa 11 C h.q.ha E A o h.q.hv.2 hw m hg;exact Zaa 18 C h.q.ha E A o h.q.hv.2 hw m hg;exact ZsT 9 A j o E hw M F O S J av m yn ya hg C B;exact ZsT 4 E o A av j N M F P m J S yn ya hg D B;obtain Q|Q:=ubS h.q.hp (by decide) (409);exact ZsT 5 E o j A Q M F YD J S av m yn ya C hg B;exact Zoj 16 E o n av A M F YD m J I j Q D P B;obtain Q|Q:=ubS h.q.hp (by decide) (358)
  obtain K|K:=step53 i (0);exact ZsT 7 E la A Q N M O J S av yn ya C m K hg B;exact ZsT 6 E la A N M O n av yn ya J m hg j C K B;obtain K|⟨K,U⟩:=h.cash67;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsT 12 N M O E J A V ay n K j I Q D P B;exact ZsT 13 N M O o m J A V ya I n K Q j P D B;obtain V|⟨V,YC,YB,YA,YH⟩:=h.uCases;exact ZsU 15 E o M N O m K J I Q V j D P B;exact Zoj 17 E o A N M O P m J K hg YB uv C D B
  obtain ⟨Q,f⟩|⟨Q,f,l,x⟩|⟨Q,f,l,x⟩|⟨Q,f,l,x,YI⟩|⟨Q,f,l,x,YI⟩:=h.ubv high;obtain K|K:=ubS h.q.hp (by decide) (341);exact ZsT 11 s f h.pay.floor E R j K F O av yn ya J I C B;obtain V|⟨V,YC,YB,YA,YH⟩:=h.uCases;exact Zoj 27 f h.pay.floor F O J E A s K V j D P I B;exact Zoj 26 f h.pay.floor F O E uv A s j C J YB D I B;obtain K|K:=ubS h.q.hp (by decide) (341);obtain V|V:=step53 i (0);exact ZsT 10 A x E l K F O J n Q C hg yn ya V B;exact Zjl 4 f x A E R F O J n Q j I V C B
  obtain ⟨V,YC⟩|V|⟨V,YC,YB,YA⟩|⟨V,YC,YB,YA⟩:=h.ueM high;exact yk 8 Q V;exact Zjl 8 x F O J E n Q A V j K D P I B;obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay YG YC;obtain YF|YF:=step53 p (3389);exact Zjl 3 f YA E A K j F O C YF J n Q I B;exact ZsT 8 A E f K j F O YF J n Q YG ya I P B;exact Zoj 18 A l YA E f K j F O J n Q P I B;obtain K|⟨K,U,d,W,YE,YJ⟩:=h.vCases;exact ZsT 16 x F O E A s yn ya J n Q f P I K B;exact Zag 9 h.q.he.2 l R P U K
  exact Zjl 5 f x E A s F O J n Q j C I D B;exact Zjl 5 f x E A s F O J n Q j C I D B;obtain ⟨Q,f⟩|Q:=se I E;simp only at f;obtain ⟨K,U⟩|⟨K,U,d,W⟩|⟨K,U,d,W⟩|⟨K,U,d,W,YE⟩|⟨K,U,d,W,YE⟩:=h.ubv high;exact Zjl 12 R U h.pay.floor av E A s N F J j C D I B;exact Zoj 19 s W A E R N F j J n K D C I B;exact Zjl 0 j high.w5 W s E R U N F J n K P I B;exact Zjl 6 U W E A s N F J n K j C I D B;exact Zjl 6 U W E A s N F J n K j C I D B;obtain ⟨K,U⟩|⟨K,U,d,W⟩|⟨K,U,d,W⟩|⟨K,U,d,W,YE⟩|⟨K,U,d,W,YE⟩:=h.ubv high
  exact Zjl 13 R U h.pay.floor av Q A s N F J j C D I B;exact Zoj 20 s W A Q R N F j J n K D C I B;exact Zjl 1 j high.w5 W s Q R U N F J n K P I B;exact Zjl 7 U W Q A s N F J n K j C I D B;exact Zjl 7 U W Q A s N F J n K j C I D B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjl 9 R o A s av M N y m J S P un D g I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjl 10 R o A s av M N y m J S P un D cm I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zjl 11 R o A s av M N y I m J S P un D g
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FsO (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):jBa z:=by
 have h:=pay ⟨25529238,25529238,-32126984,7459716,18511766,-25971342,1784587,0,4000000010,66910786,646011,4431917,-17443415,5734731,822004,0,943701⟩ ⟨by decide,by decide,by decide,qrR⟩
 dsimp only [jBa,holds,coords,jIW,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qqQ:Rules53 .a 1024 ⟨57448320,52352588,-49621012,19128032,21867681,-40995573,-5093808,0,17690269,55904250,0,0,-18206495,5595546,1096511,0,921371⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,x,uv,av,g,ur,l,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hi
  have E:=h.bi
  have F:=h.cz
  have G:=h.q.he.2
  have I:=h.q.hL
  have J:=h.q.hr
  have O:=h.q.hv.1
  have d:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,P,N,kz,m,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,S,K⟩|⟨B,C,S,K,YA⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C,S⟩|⟨B,C⟩:=cost
  obtain ⟨M,R⟩|⟨M,R⟩|⟨M,R,U,s⟩|⟨M,R,U,s⟩|⟨M,R,U,s⟩|⟨M,R,U,s⟩|⟨M,R,U,s⟩:=h.ucJ;obtain Q|Q:=ubS h.modT (by decide) (0);exact ZaE 12 K C E F N P uv A G g D Q M;exact ZcL 4 d B N P l f K C E F D A;obtain Q|Q:=step53 i (0);obtain W|W:=ubS h.q.hp (by decide) (0);exact ZaE 11 J B N P re K C F x M A E h.b0;exact ZaE 10 P B d j W C K F x M A E h.b0;obtain W|W:=step53 k (-1);exact ZcL 3 B d K C F g W j O A J Q;exact ZaE 13 K C E F x B M j h.q.hv.2 J A W Q;exact Zis 18 B R U N K j C E F x M G A D
  exact Zis 18 B R U N K j C E F x M G A D;exact Zis 18 B R U N K j C E F x M G A D;exact Zis 18 B R U N K j C E F x M G A D;exact Zis 18 B R U N K j C E F x M G A D;exact ZcL 8 m B N P YA C E K f A D O;obtain M|⟨M,R⟩|M:=h.noGPay;exact Zae 11 h.q.he.1 B M az d hz.hw h.b0 h.q.hv.2 O;exact ZcL 10 J B N P l f C I E F D A;obtain ⟨Q,V⟩|⟨Q,V⟩|⟨Q,V,o,n⟩|⟨Q,V,o,n⟩|⟨Q,V,o,n⟩|⟨Q,V,o,n⟩|⟨Q,V,o,n⟩:=h.ucJ;exact ZcL 10 J B N P l f C I E F D A;exact ZaE 9 B V C I h.limit P j G E F f A D;exact ZcL 11 J B N P C I E F f A D O
  exact ZcL 11 J B N P C I E F f A D O;exact ZcL 11 J B N P C I E F f A D O;exact ZcL 11 J B N P C I E F f A D O;exact ZcL 11 J B N P C I E F f A D O;exact ZcL 9 J B N P l f S I E C D A;exact ZcL 12 J B N P l f C I E F D A;exact ZcL 6 d B g m I j G S E F A D;exact ZcL 5 d B g m I j G S E C A D;exact ZcL 7 d B g m I j G C E F A D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F K hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,O,N,U,J,Q,P,V,W,R,S,m,I,j⟩:=h.basics
  have D:=h.q.hi
  have M:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact Zkf 2 h.bi h.so A M K J P h.q.hK h.cz E D I F;exact ZrQ 14 B h.so E M A h.cz h.b0 h.q.he.1 D Q h.q.hv.1 I O F;exact Zkf 0 B h.so M C K J h.b0 h.cz N I gr F D;exact Zif 25 B ef h.b0 C A h.cz K J N I gr F D;exact Zkf 1 I gr A M B J hw her K h.q.hv.2 h.bi h.cz D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev Q R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,s,x,o,W,S,j,f,d,U,V,ay,m,l⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.q.hi
  have E:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have P:=h.b0
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step Q
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,I⟩|⟨D,I,O,N⟩|⟨D,I,O,N⟩|⟨D,I,O⟩:=eqn;obtain C|C:=nu;exact ZpL 14 C hk J hL I K S D n P U V Q E A B;exact ZrQ 3 hk J W R hL I P C B K E A D Q;obtain C|C:=nu;exact ZpL 15 C hk J I N K S D n P U V Q E A B;exact ZrQ 4 hk J W R I N P C B K E A D Q;obtain C|C:=nu;exact ZpL 16 C hk J I N K S D n P U V Q E A B;exact ZrQ 5 hk J W R I N P C B K E A D Q;obtain C|C:=nu;exact Zeh 12 hk lmu C J O S f P R A K F E h.q.hr B
  exact Zif 27 hk J j f rv D O h.bi K E A F B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZpL 17 j lmu y S J hs D h.q.hr P K U V A B m F;exact ZrQ 7 J hk y lmu j f D K rv R A m F B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,o,uk,ur,ue,yn,l,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.he.1
  have E:=h.q.hi
  have J:=h.q.hv.1
  have M:=h.cz
  have O:=h.q.hL
  have Q:=high.w2
  have R:=h.b0
  have V:=h.so
  have W:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩:=h.bucket n
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,F,K,s⟩|⟨B,F,K⟩|⟨B,F,K⟩|⟨B,F⟩|⟨B,F,K,s⟩|⟨B,F,K⟩|⟨B,F,K,_⟩|⟨B,F⟩:=one;exact Zaa 11 J h.q.ha B A V h.q.hv.2 hw R n;exact Zaa 18 J h.q.ha B A V h.q.hv.2 hw R n;exact ZrQ 12 la o m V B A hw K F M C n R J;obtain N|N:=ubS h.q.hp (by decide) (460);exact ZrQ 11 la V B A N F O M C R o J un n;exact ZrQ 1 B o A V O F R m M I C N D E;obtain N|N:=ubS h.q.hp (by decide) (410);exact ZrQ 6 V B la A o F s M E J n C D R
  exact Zif 26 B V F s R M C um m I N D E;obtain N|⟨N,S,f,x,YA⟩:=h.uCases;obtain U|U:=ubS h.q.hp (by decide) (358);obtain P|P:=step53 i (0);exact Zeh 11 B la A U K O M yn l N C J P R n;exact Zeh 10 B la A O K yn l M n C R N m J P;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zeh 15 K O W M B N C A m U D P ay I E;exact Zeh 9 B V A O K J M R n C D E P l N;exact ZrQ 2 B V A O K M R n C D E uv J f;obtain ⟨N,S⟩|⟨N,S,f,x⟩|⟨N,S,f,x⟩|⟨N,S,f,x,YA⟩|⟨N,S,f,x,YA⟩:=h.ubv high
  obtain U|U:=ubS h.q.hp (by decide) (341);exact ZrQ 15 Q B A o d U K F W M I E C un;obtain P|⟨P,YE,YB,YD,YC⟩:=h.uCases;exact Zkf 3 Q B high.w5 U m F K W M C P I E;exact ZrQ 13 F K W B M A d YB C E D I uv P;obtain U|U:=ubS h.q.hp (by decide) (341);obtain P|P:=step53 i (0);exact ZpL 13 A B f U K F W M g N C J n P yn l;exact ZpL 12 A B S F K W h.q.he.2 M g N C yn l I h.q.hv.2 P;exact Zeh 14 S f B A U m K F W M g N C I E;exact Zeh 13 A B Q d o S K F W M g N C I E;exact Zeh 16 S B A d m D F K W M g N C E I
  exact Zeh 16 S B A d m D F K W M g N C E I;obtain ⟨N,S⟩|N:=se I B;simp only at S;exact ZrQ 16 Q o B A d O m D F W M C E I;exact ZrQ 17 Q o N A d O m D F W M C E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrQ 8 V o la A Q O y R M D E J j I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrQ 9 V o la A Q O y R M D E J cm I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrQ 10 V o la Q A d O y I M E R j D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBU (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):qNQ z:=by
 have h:=pay ⟨57448320,52352588,-49621012,19128032,21867681,-40995573,-5093808,0,17690269,55904250,0,0,-18206495,5595546,1096511,0,921371⟩ ⟨by decide,by decide,by decide,qqQ⟩
 dsimp only [qNQ,holds,coords,qJQ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zRD:MixRules62 .aux 256 ⟨189092978,159375500,-249999980,63042572,61957543,-124999975,-16276833,0,39310472,170680652,0,29188483,-55415088,13863034,3480432,0,759544⟩ 2310504:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have E:=h.q.hL
  have F:=h.bi
  have G:=h.cz
  have I:=h.q.he.1
  have J:=h.pay.pole.1
  have N:=h.q.he.2
  have j:=h.q.hr
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,V,P,kz,l,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,D,YD,Q⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨x,M,f,m⟩|⟨x,M,f,m,YC⟩:=uqn (mix) C (by decide);obtain K|⟨K,W,o,g,YF,YE⟩:=h.vCases;obtain ⟨R,O⟩|⟨R,O⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩:=h.ucJ;exact Zgh 25 h.q.hs U ue C P Q D m G F R B A K;obtain YB|YB:=ubS h.q.hp (by decide) (0);exact Zgh 12 YA C P re Q D m G n U F B A K;exact Zgh 11 C YA Q m F D G n U B YB N A K;exact ZcX 13 C O S P Q D m G n U F B N A K;exact ZcX 13 C O S P Q D m G n U F B N A K;exact ZcX 13 C O S P Q D m G n U F B N A K
  exact ZcX 13 C O S P Q D m G n U F B N A K;exact ZcX 13 C O S P Q D m G n U F B N A K;exact Zgh 21 Q D m G C F J B V U d kz K A;exact Zgh 14 ue V kz P C Q D YC m F J B U A;obtain ⟨x,M⟩|⟨x,M,f⟩:=uhz (mix) C (by decide);obtain K|⟨K,W⟩|K:=h.noGPay;exact Zae 9 I C K az YA hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zgh 17 I j C P V D E M G F K B U A;obtain ⟨R,O⟩|⟨R,O⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩:=h.ucJ;exact Zgh 17 I j C P V D E M G F R B U A;exact ZcX 14 C O D E M G F n B h.limit V d uv A U
  exact Zgh 18 I j C P V D E M G F n B A U;exact Zgh 18 I j C P V D E M G F n B A U;exact Zgh 18 I j C P V D E M G F n B A U;exact Zgh 15 I ue C P V D E M G F n B A U;exact Zgh 18 I j C P V D E M G F n B A U;exact Zgh 16 I j C P V D E f M F J B U A
  obtain ⟨x,M⟩:=ugc (mix) C (by decide);exact Zgh 19 I j C P V D E M G F J B U A
  obtain ⟨x,M⟩:=ugT (mix) C (by decide);exact Zgh 20 I j C P V D E M G F J B U A;obtain ⟨x,M,f⟩|⟨x,M,f⟩|⟨x,M⟩:=uqo (mix) C (by decide);obtain ⟨K,W⟩|⟨K,W⟩|⟨K,W,o,g⟩|⟨K,W,o,g⟩|⟨K,W,o,g⟩|⟨K,W,o,g⟩|⟨K,W,o,g⟩:=h.ucJ;exact Zgh 13 uv D C uk l kz d f E G B F K A;exact Zgh 24 D E f G n U C F B l kz d N A;exact ZcX 15 C D o W YA f E F G d uv B n U A;exact ZcX 15 C D o W YA f E F G d uv B n U A;exact ZcX 15 C D o W YA f E F G d uv B n U A;exact ZcX 15 C D o W YA f E F G d uv B n U A
  exact ZcX 15 C D o W YA f E F G d uv B n U A;exact Zgh 23 D E f n J C M F B l kz d N A;exact Zgh 22 D E M n J G x F B l kz d N A
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,W,x,V,j,f,o,s,d,m,n,ay,Q,l⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hv.2
  have E:=h.q.hL
  have J:=h.q.hi
  have N:=h.cz
  have S:=h.so
  have U:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩:=cost
  obtain ⟨K,F⟩|⟨K,F,M⟩:=ulh (ucN mix hp) B (by decide);obtain I|I:=hf;exact ZmJ 6 C E F S N o W A Q P I R D U h.b0;exact Zok 6 B C S I E f P h.q.he.1 F h.b0 N A Q J W R;obtain I|I:=hf;exact ZmJ 7 K C S M E V A N Q P I D U h.b0 R;exact Zok 7 B C S I E f P h.q.he.1 M h.b0 N A Q J W R
  obtain ⟨K,F,M⟩:=uet (ucN mix hp) B (by decide);obtain I|I:=hf;exact ZmJ 1 B S C M E U V A N Q P I D J R;exact ZsW 17 B S I C E P f m n M h.b0 N A Q J W R;obtain ⟨K,F,M⟩|⟨K,F⟩:=umh (ucN mix hp) B (by decide);exact ZmJ 11 B O S M U F V A N Q gr her P D J;exact ZmJ 14 O E F V A N Q gr U K hw her P D J
  obtain ⟨K,F⟩:=uqh (ucN mix hp) B (by decide);exact ZmJ 10 O E F N Q gr B U A hw her j P D J
  obtain ⟨K,F⟩:=uqi (ucN mix hp) B (by decide);exact ZmJ 8 C E F N Q gr B U A hw her j P D J
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev V K hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,P,l,S,j,f,g,d,ue,n,o,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have C:=h.q.hc
  have F:=h.cz
  have I:=h.so
  have O:=h.b0
  have U:=h.bi
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain D|D:=h.step V
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 D;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;exact Zpl 14 E hk I wx1 K f n o hL wx3 O F wx0 A V C B P;obtain J|J:=ubS h.q.hp (by decide) (191);exact Zol 25 hk I wx1 wx3 U hL S A F C K E wx0 J h.q.he.2 V;obtain N|N:=step53 k (129)
  exact ZmJ 5 hk I J K wx1 O wx3 hL S P F N C D B;exact ZmJ 9 wx1 hL wx3 F hk U A C j D J K x N B;obtain E|E:=nu;exact Zpl 15 E hk I wx3 K f n o wx1 wx7 O F wx0 A V C B P;exact Zol 26 hk I wx3 wx7 U wx1 F C A E wx0 K B j P V;obtain E|E:=nu;exact Zpl 16 E hk I wx3 K f n o wx1 wx7 O F wx0 A V C B P;obtain J|J:=ubS h.q.hp (by decide) (63);exact Zol 27 hk I wx3 wx7 U wx1 S A F C K E wx0 J h.q.he.2 V;obtain N|N:=step53 k (42);exact ZmJ 3 hk I K J wx3 wx1 wx7 F S P C D O N h.q.hv.1
  obtain W|W:=step53 k (44);exact ZmJ 4 hk I J K wx3 O wx7 wx1 S P F W C D B;exact ZmJ 13 wx3 wx1 wx7 F hk U A C j D J K x W B;obtain E|E:=nu;exact ZsW 22 hk lmu E I O wx2 f d wx5 K rv h.q.hr F C A D B;exact ZmJ 15 g hk I rv wx2 U wx0 wx5 S A F C h.q.he.1 D B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-1024+2*U67<=yW:=Zaf 5 y2 ur67;obtain Q|Q:=nu;exact ZsW 24 y71 w71 lmu Q I hs f K rv h.q.hr O F A m P D B;obtain E|⟨E,s⟩:=uca nuq;exact Zol 23 hk I y71 w71 U lmu F A m Q E D j K x B;obtain J|J:=step53 k (0);exact Zol 22 hk y71 w71 Q I rv O E F S P J m D h.q.he.1 B;exact Zol 24 hk I K rv y71 w71 E U S A s F m D J B
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have I:=h.q.hL
  have J:=h.cz
  have Q:=h.bi
  have S:=h.q.he.1
  have U:=high.w2
  have W:=h.so
  have m:=h.b0
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,s⟩|⟨F,s⟩|⟨F,s⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,auxSpec] at extra;obtain ⟨C,K,M,YD⟩|⟨C,K,M⟩|⟨C,K,M⟩|⟨C,K⟩|⟨C,K,M,YD⟩|⟨C,K,M⟩|⟨C,K,M,_⟩|⟨C,K⟩:=one
  obtain ⟨g,f,P,YF⟩:=wcn (extra) C (by decide);exact Zaa 9 l h.q.ha C A W h.q.hv.2 hw m hg
  obtain ⟨g,f,P⟩:=wco (extra) C (by decide);exact Zaa 16 l h.q.ha C A W h.q.hv.2 hw m hg
  obtain ⟨g,f,P⟩:=uqj (extra) C (by decide);exact ZsW 23 A n W C hw M P K J av E B m yn ya hg l
  obtain ⟨g,f⟩:=uqk (extra) C (by decide);exact ZsW 18 C W A K I n av yn ya f m J B hg E D o
  obtain ⟨g,f,P,YF⟩:=uql (extra) C (by decide);exact ZsW 19 C W A YD n av yn ya K YF m J B hg E D o
  obtain ⟨g,f,P⟩:=uqm (extra) C (by decide);obtain O|O:=ubS h.q.hp (by decide) (89);exact ZsW 25 W la C A O M I P J B av yn ya E m o hg;obtain ⟨R,N⟩|R|⟨R,N,j,x⟩|⟨R,N,j,x⟩:=h.ueM high;exact Zol 19 C W A av uv O n Q M P I J R E F D;obtain V|⟨V,YR,YQ,YP,YO,YH⟩:=h.vCases;exact Zok 5 M I P d B J C Q E A R O S D F V;exact Zol 21 V C A n O M I P J Q B E YH R F D;obtain V|V:=ubS h.q.hp (by decide) (90);obtain YA|⟨YA,YG,YN,YM,YL,YK⟩:=h.vCases;exact Zol 20 C W V A M P I d o m J E D YA hg N;exact yk 5 N YG
  obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZmJ 2 C W M P I Q J E d V n uv o F D;exact ZsW 20 C W A M I P m J d hg E n uv o YA ya D;exact Zok 3 A j C W M I P J d o E D l m h.q.he.2 hg
  obtain ⟨g,f,P,_⟩:=uiO (extra) C (by decide);obtain O|⟨O,YC,YU,YT,YS,YI⟩:=h.vCases;obtain ⟨R,N⟩|⟨R,N,j,x⟩|⟨R,N,j,x⟩|⟨R,N,j,x,YE⟩|⟨R,N,j,x,YE⟩:=h.ubv high;exact Zok 14 U av C A lm M P K J E Q R S D F O;obtain V|V:=ubS h.q.hp (by decide) (85);exact ZsW 27 j C Q A lm V M P K F J d o E yn ya O;exact Zok 0 A C N M K P J d o Q E V S D F O;exact ZsW 26 M K P J d o Q C A lm yn ya N E D F O;obtain V|V:=ubS h.q.hp (by decide) (85);exact Zak 24 l A N lm V n h.q.hv.2 hg;exact Zok 4 M P K J d o C E Q A lm D V S F O
  exact Zok 11 N C A lm M P K J d o Q n E F S O;exact Zok 1 A C U M P K J YC E Q B n F O YI D
  obtain ⟨g,f⟩:=ued (extra) C (by decide);obtain ⟨O,YC⟩|O:=se F C;simp only at YC;exact Zok 9 high.w5 lm A C U n YC f I d B J E Q F D;obtain ⟨R,N⟩|⟨R,N,j,x⟩|⟨R,N,j,x⟩|⟨R,N,j,x,YE⟩|⟨R,N,j,x,YE⟩:=h.ubv high;exact Zok 15 U O A lm av uv n K f I J E Q R F D;exact Zok 2 A O N U K f I n S J d o E Q F D;exact ZmJ 12 high.w5 N O U n K f I J d o E Q F D;exact Zok 12 N j O A lm n K f I J d o E Q F D;exact Zok 12 N j O A lm n K f I J d o E Q F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain YB|⟨YB,YJ⟩|YB:=hb2 F;exact Zok 8 YB W A y I av n S y2 m J B s D o F;exact ZsW 21 YB W A y n av yn ya y2 YJ m J B s D o F;exact Zok 10 high.w5 lm A YB U n y y2 I d B J Q s F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zok 13 U W A y m I y2 av n S J B o cm F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zqf 0 U W A y m I n av o y2 F J yn ya B s D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zj0 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):zvI z:=by
 have h:=pay ⟨189092978,159375500,-249999980,63042572,61957543,-124999975,-16276833,0,39310472,170680652,0,29188483,-55415088,13863034,3480432,0,759544⟩ (2310504) ⟨by decide,by decide,by decide,zRD⟩
 dsimp only [zvI,holds,coords,zyo,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qtm:JRulesB72 .z .psi 256 ⟨4000000500,4000000500,-3999999980,3128389625,4000000070,-3999999975,-318103313,0,2791462475,4000000010,0,1840948348,-3836561264,0,574197660,50932651,26508608⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,x,f,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.q.hv.1
  have F:=h.q.hc
  have G:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hr
  have K:=h.q.hX
  have j:=h.so
  have m:=h.b0
  have n:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,N,Q,kz,U,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨D,E,S,R⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩:=cost
  obtain ⟨P,O,W,l⟩|⟨P,O,W,l,YB⟩:=uqn (mix) D (by decide);obtain M|M:=ubS h.q.hp (by decide) (2);obtain V|⟨V,YA⟩:=h.neg hz;obtain s|s:=ubS h.q.hp (by decide) (0);exact ZdR 18 J Q N re h.q.hK R S E V C B F;exact ZdR 24 x D j o R S s G n C E m F;exact ZdR 23 f ue N U R S E B F C un V;exact ZdR 13 j um D o R S n C E M G m F;exact ZdR 14 U j D R S N J E m F B un C;obtain ⟨P,O⟩|⟨P,O,W⟩:=uhz (mix) D (by decide);obtain M|⟨M,g⟩|M:=h.noGPay;exact Zae 9 G D M az j hz.hw m h.q.hv.2 C
  exact ZdR 22 E K I D Q f N G J M F C;obtain V|V:=step53 p (1285);exact ZdR 21 E K I D Q f N G J B F C;exact ZdR 21 E K I D Q f N G J B F C;obtain M|⟨M,g⟩|M:=h.noGPay;exact Zae 9 G D M az j hz.hw m h.q.hv.2 C;exact ZdR 22 E K I D Q f N G J M F C;exact ZdR 21 E K I D Q f N G J B F C
  obtain ⟨P,O⟩:=ugc (mix) D (by decide);exact ZdR 20 E K I D Q f N G J B F C
  obtain ⟨P,O⟩:=ugT (mix) D (by decide);exact ZdR 19 E K I D Q f N G J B F C;obtain ⟨P,O,W⟩|⟨P,O,W⟩|⟨P,O⟩:=uqo (mix) D (by decide);exact ZdR 15 m j d E O D U x o I n B F;exact ZdR 16 m j d E K D U x o I n B F;exact ZdR 17 m j d E K P U x o I n B F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R Q hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,x,m,N,S,o,n,s,d,f,j,ay,O,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hX
  have E:=h.pay.pole.1
  have I:=h.q.hi
  have J:=h.q.hL
  have V:=h.q.hv.1
  have W:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩:=cost
  obtain ⟨F,K⟩|⟨F,K,U⟩:=ulh (ucN mix hp) B (by decide);obtain P|P:=hf;exact Zpb 27 h.b0 h.so Q C D n N J h.q.hv.2 P I E O R;exact ZgW 15 o B N C h.so P D J h.b0 Q h.q.he.2 f j O V R;exact Zpb 26 S F W C h.so N D J I V h.b0 O gr R
  obtain ⟨F,K,U⟩:=uet (ucN mix hp) B (by decide);exact Zpb 25 S B W h.so N C D J I V h.b0 O gr R;obtain ⟨F,K,U⟩|⟨F,K⟩:=umh (ucN mix hp) B (by decide);exact ZkV 4 m B M ef N D Q W h.b0 K I O gr R;exact ZkV 2 M D J O gr F hw her Q S N E I
  obtain ⟨F,K⟩:=uqh (ucN mix hp) B (by decide);exact ZkV 1 M D J O gr B hw her Q S N E I
  obtain ⟨F,K⟩:=uqi (ucN mix hp) B (by decide);exact ZkV 0 C D J O gr B hw her Q S N E I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev N K hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,m,S,I,f,Q,V,j,n,O,P,s,U,o⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have E:=h.q.he.2
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain D|D:=h.step N
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 D;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide)
  have lh:=(logs rfl D).1 hL;obtain C|C:=nu;exact ZdM 13 Q C I hk hs wx1 hX wx0 lh N F K E O P B;exact ZmE 27 S I wx1 hX lh hk hs F C wx0 K E B N;obtain C|C:=nu;exact ZdM 14 Q C I hk hs wx3 wx2 wx0 wx1 N F K E O P B;exact Zom 0 S I wx3 wx2 wx1 hk hs F C wx0 K E B N;obtain C|C:=nu;exact ZdM 15 Q C I hk hs wx3 wx2 wx0 wx1 N F K E O P B;exact Zom 1 S I wx3 wx2 wx1 hk hs F C wx0 K E B N
  have lz:=(logs rfl D).2 wx0;exact ZkV 3 V h.q.he.1 I wx2 wx1 hs h.q.hK h.q.hi lz F rv h.q.hr D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain J|J:=nu;obtain C|C:=ubS h.q.hp (by decide) (445);exact ZdM 11 Q I y71 xmu lmu J hk hs W K h.q.hv.2 O P U D B;exact ZdM 12 Q I U J hk hs h.q.hi y71 hX lmu O P hL B C h.q.he.1;exact ZmE 26 V I y71 xmu hs lmu J h.q.hK K W rv h.q.hr U D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,f,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hv.1
  have F:=h.pay.pole.1
  have I:=h.q.hc
  have M:=h.q.hX
  have N:=h.q.hL
  have O:=h.q.hi
  have Q:=h.q.he.2
  have R:=h.b0
  have S:=high.w2
  have l:=h.so
  have YA:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have V:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩:=h.bucket g
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,J,K,YB⟩|⟨C,J,K⟩|⟨C,J,K⟩|⟨C,J⟩|⟨C,J,K,YB⟩|⟨C,J,K⟩|⟨C,J,K,_⟩|⟨C,J⟩:=one
  have lz:=(logs rfl E).1 J
  obtain ⟨m,j,s,YJ⟩:=wcn (extra) C (by decide);exact Zaa 9 D h.q.ha C B l YA hw R g
  obtain ⟨m,j,s⟩:=wco (extra) C (by decide);exact Zaa 16 D h.q.ha C B l YA hw R g
  have lz:=(logs rfl E).1 J
  obtain ⟨m,j,s⟩:=uqj (extra) C (by decide);exact ZgW 11 f C o la B K M yn ya lz g I V Q R D
  obtain ⟨m,j⟩:=uqk (extra) C (by decide);exact ZgW 12 f C o la B J M N yn ya g I V Q R D
  have lz:=(logs rfl E).1 J
  obtain ⟨m,j,s,YJ⟩:=uql (extra) C (by decide);exact ZgW 13 f C o la B YB K yn ya lz g I V Q R D
  obtain ⟨m,j,s⟩:=uqm (extra) C (by decide);obtain P|P:=ubS h.q.hp (by decide) (89);exact ZmE 18 C B la K J N f o F I V Q g R D;obtain ⟨W,YC⟩|W|⟨W,YC,YG,YH⟩|⟨W,YC,YG,YH⟩:=h.ueM high;exact ZmE 19 C l f B K J N V P h.q.he.1 R E W I D;obtain YF|YF:=step53 e (0);exact ZmE 23 f o K J N C I B W P V D E O;exact ZmE 24 K J N C F f I YA B O W E P YF;exact ZmE 20 C W o l V B P K J g N R YC I D;exact ZmE 21 B W o YG C l K J N O I R Q D g
  have lz:=(logs rfl E).1 J
  obtain ⟨m,j,s,_⟩:=uiO (extra) C (by decide);obtain ⟨P,U⟩|⟨P,U,YE,YD⟩|⟨P,U,YE,YD⟩|⟨P,U,YE,YD,YI⟩|⟨P,U,YE,YD,YI⟩:=h.ubv high;exact Zom 2 S C B d f V K M O lz un P I E;exact ZgW 10 d P C S B o K M h.q.he.1 yn ya lz I E D;exact Zom 3 S C B d U f O K M lz o I E un;exact Zom 7 P U o C B d K M V O lz I D E;exact Zom 7 P U o C B d K M V O lz I D E
  obtain ⟨m,j⟩:=ued (extra) C (by decide);obtain ⟨P,U⟩|P:=se E C;simp only at U;exact Zom 4 S C B d f V U M O N F un I E;exact Zom 5 S P B d f V J M O N F un I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZgW 14 f o y M N l B d V Q R yn ya n D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain x|⟨x,YL,YK⟩|x:=hb3 E;exact ZmE 25 x B la y M N f o F V Q cm R E D;exact ZmE 22 l x B d f V y YK R O cm E YL F un;exact Zom 6 S x B d f V y M O N cm E F un
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZgW 16 S V l B y M E N f yn ya YA R F n D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBI (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jlg z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,3128389625,4000000070,-3999999975,-318103313,0,2791462475,4000000010,0,1840948348,-3836561264,0,574197660,50932651,26508608⟩ (0) (0) ⟨by decide,by decide,by decide,qtm⟩
 dsimp only [jlg,holds,coords,qMh,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qwB:uAos .skip 128 ⟨14761007,14761007,-12390501,3833814,5700791,-9534465,-2560185,0,3806716,30561933,119381,2011120,-3120853,834888,467162,0,0⟩ 0 417442:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,S,um,R,o,av,uk,ur,ue,yn,ya,ay,cm,s⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.pay.pos
  have E:=h.cz
  have G:=h.q.hi
  have I:=h.q.he.2
  have V:=h.pay.pole.1
  have W:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,U,M,kz,j,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  obtain ⟨A,F,YB,YA⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩:=cost
  ·have O:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain P|⟨P,l,g,d,x,n⟩:=h.vCases
   ·obtain ⟨K,J⟩|⟨K,J⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩:=h.ucJ
    ·exact Zlg 7 h.q.hs E S ue A M O D B F K C G
    ·obtain m|m:=ubS h.q.hp (by decide) (0)
     ·exact Zlg 2 h.b0 E h.so O A M re D B F R S C G
     ·exact Zlg 4 E A O h.so D F R S C h.b0 P m I G
    ·exact Zfo 21 E A O J N M D B F R S C I G
    ·exact Zfo 21 E A O J N M D B F R S C I G
    ·exact Zfo 21 E A O J N M D B F R S C I G
    ·exact Zfo 23 E N O Q J A M F R S I C B G
    ·exact Zfo 22 E A O Q J N M F R S I C G B
   ·exact Zlg 5 E O D F V C A U S f kz G P
  ·have O:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zhf 27 o s R U A M f h.q.he.1 W O E C B
  ·have O:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zlg 0 o s R U A M f h.q.he.1 W O E C B
  ·have O:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zlg 1 o s R U A M f h.q.he.1 W O E C B
  ·have O:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain P|⟨P,l,g,d,x,n⟩:=h.vCases
   ·obtain K|K:=ubS h.q.hp (by decide) (15)
    ·exact Zai 1 B A j f K
    ·exact Zlg 6 A h.so D W R V O E C h.b0 P K I G
   ·exact Zlg 3 D W O E V A C j n kz f G P
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 I M hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,W,f,K,U,Q,j,V,m,R,S,s,N,o⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hL
  have P:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  have J:-256<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨B,D⟩|⟨B,D⟩|⟨B,D,O⟩|⟨B,D,O⟩|⟨B,D⟩:=cost
  exact Zmt 5 B h.so P F K A J h.cz h.b0 N M gr I E C;exact Zmt 1 B h.so P F K A J h.cz h.b0 N M gr I E C;exact Zmt 4 B ef P F K A J h.cz h.b0 N gr I M C E;exact ZnC 9 h.pay.floor Q F J h.cz K A B N hw gr I M C E;exact ZnC 10 h.pay.floor Q F J h.cz K A B N hw gr I M C E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S f hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,j,d,n,uk,m,ue,V,W,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.1
  have F:=h.q.hi
  have K:=h.q.hc
  have P:=h.so
  have Q:=h.cz
  have R:=h.b0
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 J;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨E,N⟩,O⟩|⟨⟨E,N,U,o⟩,O⟩|⟨⟨E,N,U,o⟩,O⟩|⟨⟨E,N,U⟩,O⟩:=wms eqn lo eqn3 ud (by decide);obtain I|I:=nu;exact ZsX 3 I P hs B hL O Q n E x R A V W K S F C;exact ZnC 17 B P hs j A hL O Q R K f I E F S C;obtain I|I:=nu;exact ZsX 4 I P hs B N O Q n E x R A V W K S F C;exact ZnC 18 B P hs j A N O Q R K f I E F S C;obtain I|I:=nu;exact ZsX 5 I P hs B N O Q n E x R A V W K S F C;exact ZnC 19 B P hs j A N O Q R K f I E F S C
  exact Zmt 6 h.q.hs P hs m rv B O Q E R A J K F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have O:=rest3 (by omega);norm_num[urn,urj] at O;obtain E|E:=nu;exact ZsX 2 B lmu E P hs m h.q.hr O Q f R A V W s J F C;exact ZnC 22 h.q.hs P hs lmu E m rv B O Q R A s J F C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have D:=h.pay.pos
  have E:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hi
  have M:=h.cz
  have O:=h.q.hL
  have Q:=high.w2
  have R:=h.q.hv.1
  have S:=h.b0
  have V:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,n⟩|⟨J,n⟩|⟨J,n⟩:=h.bucket hg
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm J
   simp only[Main,urn,urj] at jm
   obtain ⟨C,K,j,YE⟩|⟨C,K,j⟩|⟨C,K,j⟩|⟨C,K⟩|⟨C,K,j,YE⟩|⟨C,K,j⟩|⟨C,K,j,_⟩|⟨C,K⟩:=one
   ·have P:-256<=yJ:=by clear*-jm C;omega
    exact Zaa 8 R h.q.ha C B V h.q.hv.2 hw S hg
   ·have P:-256<=yJ:=by clear*-jm C;omega
    exact Zaa 15 R h.q.ha C B V h.q.hv.2 hw S hg
   ·have P:-256<=yJ:=by clear*-jm C;omega
    exact ZnC 12 V C l la B hw o D K P M A F S hg R
   ·have P:-256<=yJ:=by clear*-jm C;omega
    obtain N|⟨N,x,YL,YK,YJ,YC⟩:=h.vCases
    ·exact ZnC 3 C B la V D R P O M d A I hg F S E
    ·exact ZnC 4 C V B D P O M S A hg x YC F o I N
   ·have P:-128<=yJ:=by clear*-jm C;omega
    obtain N|N:=ubS h.q.hp (by decide) (51)
    ·exact ZrO 20 C la o B N D K P M l A F yn ya S R hg
    ·obtain U|⟨U,s,YI,YH,YG,YB⟩:=h.vCases
     ·exact Zmt 2 C V D d A K P M F S J U I N E
     ·exact ZnC 11 h.pay.floor K P M A C F YB B s J N o U I
   ·have P:128<=yJ:=by clear*-jm C;omega
    obtain N|N:=ubS h.q.hp (by decide) (44)
    ·exact ZrO 21 C la o B N D O P M l A F yn ya S R hg
    ·obtain U|⟨U,s,YI,YH,YG,YB⟩:=h.vCases
     ·obtain f|⟨f,W⟩:=h.cash67
      ·exact Zmt 3 C V D O P M d un F S J U I N E
      ·exact ZnC 5 C l B V D P O M J U S N f F I E
     ·exact ZnC 20 D O P M C A F YB B s J N o U I
   ·have P:-256<=yJ:=by clear*-jm C;omega
    obtain N|⟨N,x,YL,YK,YJ,YC⟩:=h.vCases
    ·obtain U|⟨U,s⟩:=h.cash67
     ·obtain ⟨f,W⟩|⟨f,W,YA,m⟩|⟨f,W,YA,m⟩|⟨f,W,YA,m,YF⟩|⟨f,W,YA,m,YF⟩:=h.ubv high
      ·exact yk 8 U f
      ·exact ZnC 16 W m C B Q K P M d un F R I J E
      ·exact ZrO 23 m C B g yn ya K P M d un F W J I N
      ·exact ZnC 21 W m C B g K P M d un F o N J E
      ·exact ZnC 21 W m C B g K P M d un F o N J E
     ·exact ZnC 23 Q s l C B g K P M U F I N J E
    ·exact ZnC 6 B h.pay.floor C Q K P M A x F YC J o I N
   ·have P:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨N,x⟩|N:=se J C
    ·simp only at x
     exact ZnC 7 g h.pay.floor C B Q O d A P M o F I J E
    ·exact ZnC 8 g h.pay.floor N B Q O d A P M o F I J E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have P:=jr (by omega)
   norm_num[urn,urj] at P
   exact ZnC 13 V l la Q B g D O P M A I S n J E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have P:=jr (by omega)
   norm_num[urn,urj] at P
   exact ZnC 14 V l la Q B g D O P M A I S cm J E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have P:=jr (by omega)
   norm_num[urn,urj] at P
   obtain YD|YD:=ubV hb0 (by decide) (26)
   ·exact ZrO 22 B YD g Q V l D O P M yn ya S A n I E
   ·exact ZnC 15 V l YD Q B g cm D O P S M d A I E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wzI (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 128 d C E -> 0<=T0 128 z d+C*z.mix+E*J):jJd z:=by
 have h:=pay ⟨14761007,14761007,-12390501,3833814,5700791,-9534465,-2560185,0,3806716,30561933,119381,2011120,-3120853,834888,467162,0,0⟩ (0) (417442) ⟨by decide,by decide,by decide,qwB⟩
 dsimp only [jJd,holds,coords,zQt,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (417442:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qts:JRulesB72 .e .psi 512 ⟨30078957,23233379,-29860159,4467441,19502388,-23969689,-3706690,0,4000000010,52622873,603516,4014350,-10761298,1002818,1043838,0,532311⟩ 73559 338475:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hL
  have G:=h.cz
  have I:=h.bi
  have J:=h.limit
  have K:=h.q.he.1
  have N:=h.q.hv.2
  have R:=h.q.hr
  have U:=h.q.he.2
  have V:=h.pay.pos
  have W:=h.q.hi
  have YJ:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,j,Q,kz,YH,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,F,YL,d⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  ·have f:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P,YE,l⟩|⟨YD,P,YE,l,YK⟩:=uqn (mix) D (by decide)
   ·obtain ⟨S,x⟩|⟨S,x⟩|⟨S,x,YC,YG⟩|⟨S,x,YC,YG⟩|⟨S,x,YC,YG⟩|⟨S,x,YC,YG⟩|⟨S,x,YC,YG⟩:=h.ucJ
    ·obtain O|O:=ubS h.modT (by decide) (0)
     ·exact Zsn 25 l f G V F d Q j U I uk A W B O S C
     ·exact Zsn 18 YJ D Q j l f G V F d O I A W B un C
    ·obtain O|O:=ubS h.q.hp (by decide) (0)
     ·obtain M|⟨M,g⟩:=h.neg hz
      ·exact Zsn 26 h.q.hK D Q j re l f G V F d n un A I h.b0 C
      ·exact Zsn 22 YH D j re l f G V F d n I M A W un C
     ·exact Zsn 24 l f G V F d YJ Q n I O s uv un A W C
    ·exact Zev 1 YC x D Q l f G V F d s U n S I A W C
    ·exact Zev 1 YC x D Q l f G V F d s U n S I A W C
    ·exact Zev 1 YC x D Q l f G V F d s U n S I A W C
    ·obtain O|O:=ubS h.q.hp (by decide) (0)
     ·exact Zab 21 U YC O D x
     ·exact Zrf 26 N YJ YG I Q x D O K l f G F d n S A C
    ·exact Zrf 25 YJ YC YG x D Q I s l f G F d n S A B C
   ·exact Zsn 19 YJ j D Q re YK f V F d l B h.pay.pole.1 I A W C
  ·have f:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩|⟨YD,P,YE⟩:=uhz (mix) D (by decide)
   ·obtain S|⟨S,x⟩|S:=h.noGPay
    ·exact Zae 10 K D S az YJ hz.hw h.b0 N B
    ·obtain O|⟨O,m⟩:=h.cash67
     ·exact yk 6 S O
     ·exact ZqF 5 re m az ur D Q hz.hw P f E G F S I W B A C
    ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩:=h.ucJ
     ·exact Zev 16 P m S F f E G az D I hz.hw j s N B un A C
     ·exact Zrf 22 D S m P I J s j U f E G F B n A un C
     ·obtain M|M|M|⟨M,g⟩|M|M|M:=h.zero67
      ·exact yk 8 O M
      ·exact gk 0 m M
      ·exact Zrf 24 s j M o Q J D hz.hw I P n O f F E G A C
      ·exact Zev 17 P f g E G D Q j F J n O I N B A R C
      ·exact Zev 2 M o P f E G F D n O Q K I N R A B C
      ·exact Zev 4 M P D Q K f E G F J n O I N B A R C
      ·exact Zev 8 M P f E G J F D n O I Q s A K B R C
     ·obtain M|M|M|⟨M,g⟩|M|M|M:=h.zero67
      ·exact yk 8 O M
      ·exact gk 0 m M
      ·exact ZqF 4 o M J D Q s I P f F E G K n O R A C
      ·exact Zev 3 g o I J D Q s j P f G F E n A B un C
      ·exact ZqF 3 o M P f E G F D Q re I N B n O A R C
      ·obtain YF|YF:=step53 p (2518)
       ·exact Zev 7 M P f E G F J n D I Q s A j K un B C
       ·exact Zsn 23 R D Q j P f E G F YF n I A W B un C
      ·exact Zev 8 M P f E G J F D n O I Q s A K B R C
     ·exact Zev 21 P f o E G F D I YA Q s K n O R A B C
     ·obtain M|M|M|⟨M,g⟩|M|M|M:=h.zero67
      ·exact yk 8 O M
      ·exact gk 0 m M
      ·exact Zev 20 P f M E G F J D Q R n O I s A K B C
      ·exact Zev 19 P f M E D Q I J N j B G F R n A un C
      ·exact ZqF 1 o M P f F E G D Q K I N n O B R A C
      ·obtain YF|YF:=ubS h.q.hp (by decide) (0)
       ·exact Zev 5 M P f D Q YF E G F J n O I N B A R C
       ·exact Zev 6 M P f E G F J D n O I Q N B A YF K C
      ·exact Zev 8 M P f E G J F D n O I Q s A K B R C
     ·obtain M|M|M|⟨M,g⟩|M|M|M:=h.zero67
      ·exact yk 8 O M
      ·exact gk 0 m M
      ·exact Zev 22 P M J D Q j n O f E G F I s A K B C
      ·exact Zev 18 P f g E G F J n D I Q N A j K un B C
      ·exact ZqF 2 o M P f F E G D Q K I N n O B R A C
      ·exact Zev 7 M P f E G F J n D I Q s A j K un B C
      ·exact Zev 8 M P f E G J F D n O I Q s A K B R C
   ·exact Zev 23 YE rb h.pay.floor az f F E P D hz.hw j I s N B um A C
  ·have f:-2048<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩:=ugc (mix) D (by decide)
   obtain S|⟨S,x⟩|S:=h.noGPay
   ·exact Zae 15 K D S az YJ hz.hw h.b0 N B
   ·exact Zrf 27 N Q x h.pay.floor av I j D s hz.hw re P f F E G A C
   ·obtain O|⟨O,m⟩:=h.cash67
    ·obtain ⟨M,g⟩|⟨M,g⟩|⟨M,g,YI,YB⟩|⟨M,g,YI,YB⟩|⟨M,g,YI,YB⟩|⟨M,g,YI,YB⟩|⟨M,g,YI,YB⟩:=h.ucJ
     ·exact yk 8 O M
     ·exact Zrf 23 D S g P I J s j U f E G F B n A un C
     ·exact Zev 13 P f YB E G F D Q K J R n O I N A B C
     ·exact Zev 14 P f YB E G D Q I J s F j U n B A un C
     ·exact Zev 11 P f YB E G F D I YI Q s K n O R A B C
     ·exact Zev 25 S YB D P f F E G J j s U I W n un A C
     ·exact Zev 27 S YB D P F f E G J j s U I W n A un C
    ·exact ZqF 6 re m az ur D Q hz.hw P f E G F O I W B A C
  ·have f:-2048<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩:=ugT (mix) D (by decide)
   obtain S|⟨S,x⟩|S:=h.noGPay
   ·exact Zaq 16 K D S az YJ hz.hw h.b0 N B
   ·exact Zev 0 N Q x h.pay.floor av I j D s hz.hw re P f F E G A C
   ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩:=h.ucJ
    ·exact Zev 9 P m S F f E G az D I hz.hw j s N B un A C
    ·exact Zev 24 D S m P I J s j U f E G F B n A un C
    ·exact Zev 12 P f o E G F D Q K J R n O I N A B C
    ·exact Zev 15 P f o E G D Q I J s F j U n B A un C
    ·exact Zev 10 P f o E G F D I YA Q s K n O R A B C
    ·exact Zev 26 S o D P f F E G J j s U I W n un A C
    ·exact ZqF 0 S o D P F f E G J j s U I W n A un C
  ·have f:-2048<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,P,YE⟩|⟨YD,P,YE⟩|⟨YD,P⟩:=uqo (mix) D (by decide)
   ·exact Zsn 20 uv F n D uk YH kz s YE f E G V I A W C
   ·exact Zsn 21 uv F n D uk YH kz s YE f E V P I A W C
   ·obtain S|S:=ubS h.q.hp (by decide) (127)
    ·exact Zai 10 B YD YH s S
    ·exact Zsn 27 uk P F n YH uv kz s S f V E G I A W C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 S j hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,g,o,uv,n,uk,ur,ue,x,d,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.1
  have D:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.pay.pole.1
  have N:=h.cz
  have O:=h.bi
  have U:=h.q.hv.1
  have m:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have V:-2048<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,E⟩|⟨C,E⟩|⟨C,E,R⟩|⟨C,E,R⟩|⟨C,E⟩:=cost
  obtain ⟨Q,M⟩|⟨Q,M,P⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;obtain f|f:=ubV hb0 (by decide) (-49);exact ZsY 6 M lf h.pay.floor x d V E f I K O uk j h.q.hv.2 U N l A W S;exact ZsZ 19 B h.pay.floor n j M E f V I N uk l J O K F A W S;exact ZsY 14 C M E m K V O D I n U N J F x d A B W S;obtain K|K:=hf;exact Zon 27 Q E m P V D I N O o j B g A K F W S;exact ZsY 13 C E m K P V O D I n U N J F x d A B W S
  obtain ⟨Q,M,P⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zon 20 C m P V D E I N O o uv j K F A B W S;obtain f|f:=h.far1 S more C;obtain s|s:=ubS h.q.hp (by decide) (281);exact ZsY 7 j m C K s P V D E I N h.b0 J n A x d U W S;exact ZsZ 1 C m K n o P V D E I N O j s A F B W S;exact ZsY 1 C m K P V O D E I n U N J F x d A B W f;obtain ⟨Q,M,P⟩|⟨Q,M⟩:=umh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zta 2 C R m P V D N M O o j B g A K F W S
  exact Zjm 7 R m K n j P V N D M O J gr A F l B W S;exact ZsZ 22 B h.pay.floor n j M V I N R o Q O g A hw gr F W S
  obtain ⟨Q,M⟩:=uqh (ucN mix hp) C (by decide);exact ZsZ 21 B h.pay.floor n j M V I N R o C O g A hw gr F W S
  obtain ⟨Q,M⟩:=uqi (ucN mix hp) C (by decide);exact ZsZ 20 B h.pay.floor n j M V I N E o C O g A hw gr F W S
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,f,s,m,uk,x,ue,n,o,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have P:=h.q.hv.1
  have Q:=h.bi
  have S:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,psiSpec] at eqn2;specialize eqn3 K;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;exact Zqt 11 I S hs wx3 O B wx1 m P N hL wx0 Q E F n o A U C J;exact ZsZ 25 wx3 O B S hs wx1 N hL Q f s I j F wx0 A C U J;obtain I|I:=nu;exact Zqt 12 I S hs wx7 O B wx3 m P N wx1 wx0 Q E F n o A U C J
  exact ZsZ 27 wx7 O B S hs wx3 N wx1 Q f s I j F wx0 A C U J;obtain I|I:=nu;exact Zqt 13 I S hs wx7 O B wx3 m P N wx1 wx0 Q E F n o A U C J;obtain V|V:=step53 k (85);exact ZsZ 6 hk S I j wx7 O N B wx1 wx3 h.b0 f l A wx0 V P U J;exact Zjm 0 wx7 O N B wx1 wx3 f hk s j C Q I wx0 V A F U J;obtain I|I:=nu;exact ZsY 16 uk h.q.hs lmu I m x hs rv wx5 O N B wx2 E K Q A F C J;exact Zta 3 wx5 O B S hs wx2 N wx0 rv x g Q E F K A C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain W|W:=nu;exact Zqt 10 W S hs w71 y71 lmu hL O B m P N Q E F n o A C d K;exact ZsZ 14 w71 O B S hs y71 N lmu W f x rv j Q F A C d K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hc
  have E:=h.q.he.1
  have F:=h.q.hv.1
  have J:=h.pay.pos
  have K:=h.cz
  have M:=h.q.hi
  have P:=h.q.hL
  have Q:=h.bi
  have W:=high.w2
  have x:=h.pay.pole.1
  have l:=h.so
  have YD:=h.b0
  have YE:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YI⟩|⟨I,YI⟩|⟨I,YI⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,N,S,YA⟩|⟨D,N,S⟩|⟨D,N,S⟩|⟨D,N⟩|⟨D,N,S,YA⟩|⟨D,N,S⟩|⟨D,N,S,_⟩|⟨D,N⟩:=one
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YH,o,m,YG⟩:=wcn (extra) D (by decide)
    exact Zaa 10 F h.q.ha D B l h.q.hv.2 hw YD hg
   ·have f:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YH,o,m⟩:=wco (extra) D (by decide)
    exact Zaa 17 F h.q.ha D B l h.q.hv.2 hw YD hg
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YH,o,m⟩:=uqj (extra) D (by decide)
    exact ZsZ 16 la g av s l D B hw m f J S K N A YD hg F C
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YH,o⟩:=uqk (extra) D (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (230)
    ·exact ZsZ 3 D la s B R o f P K J N x A YD av un F hg C
    ·obtain O|O:=ubS h.q.hp (by decide) (231)
     ·obtain U|⟨U,YJ⟩:=h.cash67
      ·exact Zon 22 D l o f J N P K Q g U I A s R E M C
      ·exact ZsZ 2 D l av B o I f J N P K Q s U R A M E C
     ·exact Zon 21 D l o f J N P K Q g uv I A s O E M C
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YH,o,m,YG⟩:=uql (extra) D (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (204)
    ·exact ZsZ 4 D la s B R YG f K J N YA x A YD av un F hg C
    ·obtain O|O:=ubS h.q.hp (by decide) (205)
     ·obtain U|⟨U,YJ⟩:=h.cash67
      ·obtain V|V:=step53 k (307)
       ·exact Zon 25 D l R s YG f K J N YA g U A I YD V F C
       ·exact Zta 0 YG f K J D N YA g U Q V A R s E I M C
      ·obtain V|⟨V,YN,YM,YL,YU⟩:=h.uCases
       ·exact Zon 23 D l YG f J YA K N Q U I A s R V E M C
       ·exact ZsZ 15 s l D B O YG f K J N YA U YD A uv YM F hg C
     ·exact Zon 24 D l YG f J YA K N Q g uv I A s O E M C
   ·have f:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YH,o,m⟩:=uqm (extra) D (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (179)
    ·obtain O|O:=step53 e (0)
     ·exact Zam 18 F D l s YD B h.q.ha hg R O
     ·exact ZsZ 5 D la B m f P av F K J g S x M YD A hg O C
    ·obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZsY 12 m f J S P K D g av Q B O ay A s R E I M C
     ·obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·obtain V|V:=step53 k (333)
       ·exact ZaH 8 F l D s B R YD U ay I V
       ·obtain YK|⟨YK,YS⟩:=h.cash67
        ·obtain YQ|YQ:=ubS h.q.hp (by decide) (180)
         ·exact Zta 1 m f P K J D S g YK Q V A R s E I M C
         ·exact ZsY 11 m f P K h.pay.floor S D g YK Q A B U ay s YQ E M I C
        ·exact Zjm 1 m YS av B f S P K YK D R s E Q I A V M C
      ·obtain V|V:=ubS h.q.hp (by decide) (180)
       ·exact ZsY 8 s l D B V m f P K J S g YD um A F U ya hg C
       ·exact Zon 26 D l m f J S P K Q g uv I A s V E M C
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YH,o,m,_⟩:=uiO (extra) D (by decide)
    obtain ⟨R,n⟩|⟨R,n,YF,YC⟩|⟨R,n,YF,YC⟩|⟨R,n,YF,YC,YT⟩|⟨R,n,YF,YC,YT⟩:=h.ubv high
    ·obtain O|⟨O,j⟩:=h.cash67
     ·exact yk 6 R O
     ·exact Zjm 10 W j av D B lm m f S K N R Q A s M E I C
    ·obtain O|O:=ubS h.q.hp (by decide) (170)
     ·exact ZsY 5 B YC D Q YF O s m f S K N hg g R A F yn ya C
     ·obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain V|V:=step53 p (1679)
       ·exact ZsY 15 YC Q D s B O m f K N S g R A V F U ay C I
       ·exact ZsY 9 m f K N S V D g R Q B U ay A s O E I M C
      ·obtain ⟨V,YN⟩|V|⟨V,YN,YM,YL⟩|⟨V,YN,YM,YL⟩:=h.ueM high
       ·exact yk 8 R V
       ·exact Zac 4 ya U V
       ·exact ZsY 3 B YF YL D n s m f S K N g R Q A U ya I M C
       ·exact ZsY 2 B n YL D YF s m f S K N g R Q A U ya I M C
    ·obtain ⟨O,j⟩|O|⟨O,j,YB,d⟩|⟨O,j,YB,d⟩:=h.ueM high
     ·exact yk 8 R O
     ·obtain U|U:=ubS h.q.hp (by decide) (170)
      ·exact ZaB 17 h.q.he.2 B W n lm U h.q.ha hg
      ·exact ZaC 27 M W n YF B U I O
     ·exact ZsZ 10 B n d D YB s m f S K N g R Q A I j M C
     ·obtain U|U:=ubS h.q.hp (by decide) (209)
      ·obtain V|V:=ubS h.q.hp (by decide) (171)
       ·exact ZsZ 12 lm d D B W n V m f S K N Q M g R A I C
       ·exact ZsZ 24 n d B D YE V s m f S K N g R Q A M I C
      ·exact ZsZ 23 n h.pay.floor B D YE U s m f S K N g R Q A I M C
    ·obtain O|O:=ubS h.q.hp (by decide) (171)
     ·exact Zjm 6 n YC Q D B lm O s m f K N S g R A I F C
     ·exact ZsZ 26 m f S YC B Q D YE s F K N g R A O I E C
    ·obtain O|O:=ubS h.q.hp (by decide) (171)
     ·exact Zjm 6 n YC Q D B lm O s m f K N S g R A I F C
     ·obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2)
      ·exact ZsY 10 m f K N S YC g R Q D A s M B U ay O E I C
      ·exact ZsY 4 B YC D YE m f S K N Q g R s F U ya A E I C
   ·have f:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YH,o⟩:=ued (extra) D (by decide)
    obtain ⟨R,n⟩|R:=se I D
    ·simp only at n
     obtain ⟨O,j⟩|⟨O,j,YB,d⟩|⟨O,j,YB,d⟩|⟨O,j,YB,d,YP⟩|⟨O,j,YB,d,YP⟩:=h.ubv high
     ·exact Zjm 8 W j h.pay.floor av D B lm o n f P K Q s F A E I C
     ·exact ZsZ 17 j d B D W o f n P K Q s g O A F I E C
     ·obtain ⟨U,YJ⟩|U|⟨U,YJ,YR,YO⟩|⟨U,YJ,YR,YO⟩:=h.ueM high
      ·exact yk 8 O U
      ·exact ZsZ 13 lm d D j W B o f n P K U Q g O M A I C
      ·exact ZsZ 11 B j YO D YR s o f n P K g O Q A I YJ M C
      ·obtain V|V:=ubS h.q.hp (by decide) (170)
       ·exact Zaj 21 h.q.he.2 h.q.hv.2 j lm V YJ hg
       ·exact Zjm 2 YE j YO lm D W s o f n P K g O Q A M I C
     ·exact Zjm 4 j d D B lm o f n P K g O Q A s F E I C
     ·exact Zjm 4 j d D B lm o f n P K g O Q A s F E I C
    ·obtain ⟨O,j⟩|⟨O,j,YB,d⟩|⟨O,j,YB,d⟩|⟨O,j,YB,d,YP⟩|⟨O,j,YB,d,YP⟩:=h.ubv high
     ·exact Zjm 9 W j h.pay.floor av R B lm o N f P K Q s F A E I C
     ·exact ZsZ 18 j d B R W o f N P K Q s g O A F I E C
     ·exact Zjm 3 YE j d lm R W s o f N P K g O Q A M I C
     ·exact Zjm 5 j d R B lm o f N P K g O Q A s F E I C
     ·exact Zjm 5 j d R B lm o f N P K g O Q A s F E I C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact ZsZ 7 B l W lm av y2 f J y P K Q x un M A E YI I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact ZsZ 8 B l W lm av y2 f J y P K Q x un M A E cm I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact ZsZ 9 B la W lm av y2 I f J g y P K Q x M A E YI
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBG (z:wb9) (J:ℚ) (b:J+2048<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jHd z:=by
 have h:=pay ⟨30078957,23233379,-29860159,4467441,19502388,-23969689,-3706690,0,4000000010,52622873,603516,4014350,-10761298,1002818,1043838,0,532311⟩ (73559) (338475) ⟨by decide,by decide,by decide,qts⟩
 dsimp only [jHd,holds,coords,qQl,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1353900:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zP1:Rules53 .p 32 ⟨147828100,85943850,-142553969,40307486,47204328,-82023283,-31776898,-1829462,7269497,70254883,0,9543148,-17991166,57173,256424,2503769,1585242⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,d,um,j,uv,av,s,o,g,yn,S,ay,cm,rb⟩:=h.basics
  have C:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.limit
  have G:=h.q.hi
  have I:=h.q.hv.1
  have J:=h.bi
  have K:=h.q.hL
  have P:=h.q.hX
  have R:=h.cz
  have l:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,Q,N,kz,U,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,A,F,M⟩|⟨B,A,F,M,n⟩|⟨B,A⟩|⟨B,A,F⟩|⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=cost
  obtain O|⟨O,m,YD,YC,YB,YA⟩:=h.vCases;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqO 11 W R A B N I J g h.q.hr d M h.q.he.1 F D C;obtain V|V:=step53 e (0);exact ZqO 12 s B j h.so R A F M D E J G W S O V;exact ZqO 13 E g B N R J G A I S M V F D C;exact ZqO 6 R A S M m F D C B Q d J x kz G O;exact ZqO 5 h.so E Q B N f M A S n F D C J G I;obtain O|⟨O,m⟩|O:=h.noGPay;exact ZqO 1 Q O j E B N hz.hw J R K f h.q.he.1 P S A D;exact ZqO 8 o E Q B N f R K S A P D O J G I
  exact ZqO 7 o E Q B N f R K S A P D C J G I;exact ZqO 9 o E Q B N f A K S F P D C J G I;exact ZqO 10 o E Q B N f R K S A P D C J G I;exact ZqO 2 h.so s j E B U R K S A F D x l J G;exact ZqO 3 h.so s j E B U A K P S F D x l J G;exact ZqO 4 h.so s j E A B U R K P S D x l J G
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 P Q hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,S,j,W,O,U,m,f,n,V,K,x,M,s⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hv.2
  have F:=h.q.hi
  have I:=h.q.hX
  have N:=h.limit
  have R:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨C,B⟩|⟨C,B,D⟩|⟨C,B,D⟩|⟨C,B⟩:=ucN cost hp
  exact Zoo 2 C B h.so h.cz h.q.hL N K I A M O gr her Q E h.bi F;exact Zoo 3 B h.so h.cz h.q.hL N K D I A M O gr her Q E h.bi F;obtain J|J:=hf;exact Zop 11 C h.so h.cz B N K D I A M R O E h.bi J F P;exact Zop 10 C h.so U J h.cz B K D I her R A M h.bi F P S;exact Zoo 0 h.cz h.q.hL N M gr C hw her K B I A R O h.bi E F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,V,d,o,f,W,g,s,j,x,S,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have R:=h.limit
  have n:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,F⟩|⟨C,F,K,Q⟩|⟨C,F,K,Q⟩|⟨C,F,K⟩:=eqn;obtain E|E:=nu;exact Ztb 12 E hk N O hL F S hX A C I B W h.q.ha P D V U;exact Ztb 9 O hL R S F N hs hX I A B f E n P D C U;obtain E|E:=nu;exact Ztb 13 E hk N O F Q S K A C I B W h.q.hv.1 P D U V;exact Ztb 10 O F R S Q N hs K I A B f E n P D C U;obtain E|E:=nu;exact Ztb 14 E hk N O F Q S K A C I B W h.q.hv.1 P D U V;exact Ztb 11 O F R S Q N hs K I A B f E n P D C U
  exact Zoo 1 s j O C R N hs rv h.q.hr S K F I A P D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Ztb 15 C hs N y xmu lmu hL O S A B P D W h.q.ha m V J;exact Ztb 8 hk N O lmu R y xmu C rv j o A S m B J P D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,d,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hX
  have K:=h.q.he.2
  have N:=h.cz
  have O:=h.bi
  have R:=high.w2
  have S:=h.q.hL
  have U:=h.so
  have W:=h.q.hv.1
  have f:=h.q.he.1
  have n:=h.q.hv.2
  have s:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,m⟩|⟨J,m⟩|⟨J,m⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,D,M,o⟩|⟨C,D,M⟩|⟨C,D,M⟩|⟨C,D⟩|⟨C,D,M,o⟩|⟨C,D,M⟩|⟨C,D,M,_⟩|⟨C,D⟩:=one;exact Zaa 6 W s C A U n hw h.b0 hg;exact Zaa 13 W s C A U n hw h.b0 hg;exact Zop 17 ie hw la U C A N D I V M d F s B hg W;exact Zop 23 la C U A d N S D I V K B F O E un hg;obtain Q|⟨Q,g,YI,YH,YG,YD⟩:=h.vCases;obtain P|P:=ubS h.q.hp (by decide) (12);exact Zop 21 d x N D V M o F U C n A P K W s hg;exact Zop 18 d C x A U N D V o M F J P f O E Q
  exact Zop 12 C A U N D o V M B F K YD n g O E hg;obtain Q|Q:=ubS h.q.hp (by decide) (11);exact Zop 26 E B d x la C A Q N S V M D F W h.b0 hg;exact Zop 13 C A U N S V D M F B Q ie uv un J O E;obtain Q|⟨Q,g,YI,YH,YG,YD⟩:=h.vCases;obtain ⟨P,j⟩|⟨P,j,YB,YA⟩|⟨P,j,YB,YA⟩|⟨P,j,YB,YA,YE⟩|⟨P,j,YB,YA,YE⟩:=h.ubv high;exact Zoo 5 R d C A lm N D I V M F O E P f J Q;obtain YC|YC:=ubS h.q.hp (by decide) (10);exact Zoo 6 P x N D C O R lm hg V M I F s YC K W;exact Zop 27 f A P x C j YC N D V M I F O E J Q
  exact Zoo 7 P x N D V M I F C A lm s j O E J Q;exact Zoo 8 P j x C A lm N D I V M F O ie f J Q;exact Zoo 8 P j x C A lm N D I V M F O ie f J Q;exact Zop 14 A C R N D I V M F B K g YD O E J Q;obtain ⟨Q,g⟩|Q:=se J C;simp only at g;obtain P|⟨P,j,YB,YA,YE,YF⟩:=h.vCases;exact Zop 22 d R x C A lm N S I V D F f O E J P;exact Zop 15 A C R N S I V D F B K j YF O E J P;exact Zoo 4 high.w5 A Q R N S I V D F B ie uv n O E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain l|⟨l,YJ⟩|l:=hb2 J;exact Zop 25 la l U A d N S y I V K B m O E un J;exact Zop 24 la l U A d N YJ y I V K B m O E un J;exact Zop 16 U high.w5 A l R uv N S K V y I B m O E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zop 19 d la U R A lm x N S I K V y cm J O E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zop 20 d la U R A lm x N S I K V cm y m O E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xdH (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):qZn z:=by
 have h:=pay ⟨147828100,85943850,-142553969,40307486,47204328,-82023283,-31776898,-1829462,7269497,70254883,0,9543148,-17991166,57173,256424,2503769,1585242⟩ ⟨by decide,by decide,by decide,zP1⟩
 dsimp only [qZn,holds,coords,xhi,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zOw:EvenRules53 32 ⟨31205205,16615283,-47305943,15107168,9611076,-11143538,-13967288,-810333,3216452,12459636,0,4456843,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,O,um,f,uv,av,uk,ur,ue,yn,W,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.pay.pole.1
  have D:=h.q.hv.1
  have F:=h.bi
  have G:=h.q.hv.2
  have I:=h.q.he.2
  have K:=h.so
  have Q:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨R,d,L,kz,n,az,s⟩:=h.noG hz
  obtain J|J|J:=cost
  obtain m|m:=ubS h.q.hp (by decide) (1);obtain P|⟨P,o,YB,YA,l,g⟩:=h.vCases;obtain ⟨V,E⟩|⟨V,E⟩|⟨V,E,N,j⟩|⟨V,E,N,j⟩|⟨V,E,N,j⟩|⟨V,E,N,j⟩|⟨V,E,N,j⟩:=h.ucJ;exact Zhh 1 J Q K L x R F W P A V O;obtain C|C:=ubS h.q.hp (by decide) (0);obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain U|U:=step53 i (0);exact Zhh 9 M A f J L D C h.q.hr F O U;obtain S|S:=step53 k (-1);exact Zhh 7 M K J R G A B O h.q.hr S D;exact Zhh 8 M A B O J C F R G S U;obtain U|U:=step53 i (0)
  exact Zhh 6 A f J L C Q M W D F O U;obtain S|S:=step53 k (-1);exact Zhh 11 W s K J A R G B O h.q.hr S D;exact Zhh 12 W s A B O J C F R G S U;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);exact Zhh 0 J M K L C R F P A f O;exact Zag 2 I D R Q M W m;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zhh 2 K N C E J L F R D A f O;exact Zhh 3 E J K F R D A f C W I O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 I N C J E;exact ZcI 27 J E K L C R F P W A f O
  obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 I N C J E;exact ZcI 27 J E K L C R F P W A f O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 I N C J E;exact ZcI 27 J E K L C R F P W A f O;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zab 21 I N C J E;exact ZcI 27 J E K L C R F P W A f O;exact Zhh 10 W o A B O J L m h.q.he.1 F G P;exact ZcI 26 J K Q m R G W A F h.q.hi B O;exact Zhh 5 h.q.he.1 Q L J K W A B F G D O;exact Zhh 4 n Q J K F R h.q.hi W I A B O
 ·intro k r e w a H G c b v i p T u h lev hb0 J R hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,I,d,s,o,av,g,x,l,n,Q,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have E:=h.q.hv.2
  have F:=h.limit
  have K:=h.bi
  have M:=h.q.hi
  have W:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain L|L:=ubV hb0 (by decide) (0)
  obtain P|P:=ubS h.q.hp (by decide) (1);obtain O|⟨O,V,U,S,m,j⟩:=h.vCases;obtain C|C:=step53 k (0);obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZgX 7 L J D W K R f B h.q.hr A I O;obtain N|N:=step53 i (0);exact ZnU 27 J W K h.q.he.1 B A F D I Q h.q.hv.1 C N;exact ZgX 6 L J W F Q B f R E K A N I;exact ZgX 2 J F Q B A L P h.q.he.2 I K M C O;obtain C|C:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain D|D:=step53 k (1);exact ZgX 0 J C R B A I K U S D E M
  exact ZgX 1 J C R B A L W I K D E M;exact Zac 3 Q C V;exact ZgX 5 L J W F Q B P R E K M A I;exact ZgX 13 L J F W hw Q R B A I K E M
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,P,um,ut,uv,av,uk,ur,ue,yn,R,ay,f,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.hv.2
  have E:=h.bi
  have I:=h.q.hc
  have K:=high.w5
  have M:=h.q.he.1
  have O:=h.q.hv.1
  have Q:=h.q.hi
  have U:=h.so
  have W:=high.w2
  have l:=high.step66
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have S:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high.toHigh53
  obtain V|⟨V,d,Z2,Z3,Z4,Z5⟩:=h.vCases
  obtain F|F:=ubV hb0 (by decide) (2);obtain D|D:=ubS h.q.hp (by decide) (12);exact ZnU 22 la U F B R D S C O A f P s;obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain J|J:=step53 e (0);obtain N|N:=step53 k (19);exact ZgX 15 L U E S D J A f s P N O;exact ZgX 19 f B F U L ay A P E N S Q J;exact ZgX 9 F f B U E C L ay A P D V J;exact ZgX 8 F U B E S D L R A f V P s;obtain D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩:=h.bucket s;obtain L|L|L:=l (0) Q M A;obtain J|J:=ubS h.q.hp (by decide) (11)
  exact ZnU 21 x F K J S E C R I A P D V;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);exact ZgX 12 L N F K J E S I A P D V;exact ZgX 11 L N B F K E S R I A P D V;obtain J|J:=ubS h.q.hp (by decide) (10);exact ZgX 14 J S F E W B R I A P L O D;exact ZgX 18 R I A F E Q B J M av D L P;obtain J|J:=ubS h.q.hp (by decide) (11);exact ZnU 21 x F K J S E C R I A P D V;obtain N|N|N:=l (1) Q M A;exact ZgX 3 J N B F K S E R I A P D V;exact ZgX 16 R I A P F E Q B N J M V D
  obtain m|m:=ubS h.q.hp (by decide) (12);exact Zch 20 h.q.he.2 K B m C O s N;obtain j|j|j:=l (2) Q M A;exact ZgX 4 m j B F K S E R I A P D V;exact ZgX 17 R I A P F E Q B j m M V D;obtain g|g:=ubS h.q.hp (by decide) (13);exact Zch 21 h.q.he.2 K B g C O s j;exact ZnU 26 M g B F K S E R I A P D V;exact ZnU 19 x B la U R n D S E C A P V;obtain L|L:=ubV hb0 (by decide) (7);exact ZnU 14 B la L U E S C O R A f P D;obtain J|J:=ubV hb0 (by decide) (8);obtain N|N:=ubS h.q.hp (by decide) (31)
  exact Zal 25 h.q.he.2 x N C O h.q.ha D;exact ZgX 10 J x U W N E S R A f V P D;exact ZnU 25 M x B J K E S R A f P D V;exact ZnU 20 x B la U R f n S E C A P V;obtain F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩:=h.bucket s;obtain D|D:=ubV hb0 (by decide) (2);obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnU 15 B D U S E C V L I A d P s;exact Zac 3 R L d;exact ZnU 23 Q S D E W B R I A P d V F;exact ZnU 17 B W U R S o F E C d A P V;obtain D|D:=ubV hb0 (by decide) (7);exact ZnU 16 B D U R S E C V A f d P F
  exact ZnU 24 Q S D E W B R A f P d V F;exact ZnU 18 B W U R S f o E C d A P V
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FTt (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):xZf z:=by
 have h:=pay ⟨31205205,16615283,-47305943,15107168,9611076,-11143538,-13967288,-810333,3216452,12459636,0,4456843,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zOw⟩⟩
 dsimp only [xZf,holds,coords,jaa,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zXK:Rules53 .p 16 ⟨43407712,33862928,-21141229,8049874,16097373,-24147107,-6267350,712053,1926343,14431846,562704,3433550,-8463245,3429551,917976,0,798576⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,V,ya,W,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hL
  have D:=h.q.he.1
  have G:=h.limit
  have I:=h.bi
  have K:=h.cz
  have N:=h.pay.pos
  have O:=h.q.hr
  have Q:=h.q.hi
  have f:=h.q.he.2
  have YB:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,x,P,kz,YA,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨F,E,s,m⟩|⟨F,E,s,m,YD⟩|⟨F,E⟩|⟨F,E,s⟩|⟨F,E⟩|⟨F,E,s⟩|⟨F,E,s⟩|⟨F,E⟩:=cost
  obtain ⟨J,S⟩|⟨J,S⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩:=h.ucJ;exact Zcp 10 h.so x F ue P V N E m B K J I Q A;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain R|R:=step53 i (0);exact Zgs 4 h.q.hK V F P x N E m B K U A I h.b0 un;exact Zcp 3 F V h.so N E m U J B K I O g A R;exact Zgs 11 G ya M F P ue N E m B K A U un I Q;exact Zcp 2 F S n P N W E m U J B K A f I Q;exact Zcp 2 F S n P N W E m U J B K A f I Q;exact Zcp 2 F S n P N W E m U J B K A f I Q
  exact Zcp 15 n j S F P W E m U J B K g I Q A;exact Zcp 18 n j S F P g I Q W E m U J B K A;exact Zcp 11 h.so V F P ue N U E YD B YB m A I Q;obtain ⟨J,S⟩|⟨J,S⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩:=h.ucJ;exact Zcp 9 x S ur F I P hz.hw O N C V E h.q.ha B K A;exact Zcp 19 ue F rb S G C W E B I g Q f K U J;obtain M|M|M|M|⟨M,o⟩|M|M|M:=h.ucM;exact yk 8 J M;exact gk 0 S M;exact Zgs 8 j C V E U J B F I P Q K M O D A;exact Zcp 27 Q V M G F P I C W E U J B K D A;exact Zcp 21 V o G F I P C W E U J B K D O A
  exact Zcp 14 n M F P V W C I h.q.hv.2 E U J B K D A;exact Zcp 23 V M G F I P C W E B K U x D un A;exact Zcp 25 V M G F I P C W E U J B K D O A;obtain M|M|M|⟨M,o⟩|M|M|M:=h.zero67;exact yk 8 J M;exact gk 0 S M;exact Zgs 0 Q V M G F P I C W E U J B K D A;exact Zcp 22 V o G F I P C W E U J B K D O A;exact Zgs 9 j M V C E U J B F P D I Q K O A;exact Zcp 24 V M G F I P C W E U J B K D O A;exact Zcp 26 V M G F I P C W E U J B K D O A;exact Zcp 16 n j F P V W C I g D E U J B K A;obtain M|M|M|⟨M,o⟩|M|M|M:=h.zero67
  exact yk 8 J M;exact gk 0 S M;exact Zgs 0 Q V M G F P I C W E U J B K D A;exact Zcp 22 V o G F I P C W E U J B K D O A;exact Zgs 6 j M V F I P Q C E U J B O K D A;exact Zcp 24 V M G F I P C W E U J B K D O A;exact Zcp 26 V M G F I P C W E U J B K D O A;obtain M|⟨M,o⟩|M:=h.noGPay;obtain R|R|R|⟨R,YC⟩|R|R|R:=h.zero67;exact yk 8 J R;exact gk 0 S R;exact Zgs 0 Q V R G F P I C W E U J B K D A;exact Zcp 22 V YC G F I P C W E U J B K D O A;exact Zgs 7 j R V F I P C W E U J B K D O A
  exact Zcp 24 V R G F I P C W E U J B K D O A;exact Zcp 26 V R G F I P C W E U J B K D O A;exact yk 8 J M;obtain R|R|R|⟨R,YC⟩|R|R|R:=h.zero67;exact yk 8 J R;exact gk 0 S R;exact Zgs 0 Q V R G F P I C W E U J B K D A;exact Zcp 22 V YC G F I P C W E U J B K D O A;exact Zgs 7 j R V F I P C W E U J B K D O A;exact Zcp 24 V R G F I P C W E U J B K D O A;exact Zcp 26 V R G F I P C W E U J B K D O A;exact Zgs 10 hz.hw V F P x C N s B E YB I un Q A;obtain J|⟨J,S⟩|J:=h.noGPay
  obtain ⟨M,o⟩|⟨M,o⟩|⟨M,o,l,d⟩|⟨M,o,l,d⟩|⟨M,o,l,d⟩|⟨M,o,l,d⟩|⟨M,o,l,d⟩:=h.ucJ;exact Zcp 4 J o F I P N C V E B av x O K D A;exact Zgs 2 F J h.so o G C N W E U M B K g h.q.hv.2 A;exact Zgs 1 O J d G F P I C W E U M B K D A;exact Zcp 6 J d I G F P g re C A W E U M B K;exact Zcp 17 l d F P V W C I g D E U M B K A;exact Zcp 8 x J d F P g re G I U M C W E B K;exact Zcp 5 J d I F P G x g C W E B K U un A;exact Zcp 7 h.pay.floor x S F P hz.hw I av N C V h.q.ha E B K A;exact Zgs 5 J U av C V F P az E B h.q.ha K I g D A
  exact Zcp 12 h.so V U uk F YA C N s B K g I Q f;exact Zcp 13 h.so V U uk F YA C N s B g E I Q f;obtain J|J:=ubS h.q.hp (by decide) (3);exact Zai 5 A F YA g J;obtain M|M:=ubV hb0 (by decide) (-3);exact Zcp 20 V C N E B M kz YA uk U YB K I Q f;exact Zgs 3 M az E h.so uk U C N W B g J f K I Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N l hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,j,s,V,S,U,m,o,x,M,n,ay,O,g⟩:=h.basics
  have A:=h.pay.pos
  have D:=h.pay.pole.1
  have E:=h.q.he.2
  have I:=h.q.hi
  have K:=h.q.hL
  have P:=h.cz
  have Q:=h.bi
  have R:=h.q.hv.2
  have W:=h.so
  have f:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨F,B⟩|⟨F,B,J⟩|⟨F,B,J⟩|⟨F,B⟩:=ucN cost hp
  obtain C|C:=hf;exact ZmD 8 M K A B O W P m S j Q D E C I N;exact ZmD 11 F B W C K A M Q O P U h.q.ha D E f N I;obtain C|C:=hf;exact ZmD 13 B M W V S R K A J O P Q E C I N;exact ZmD 12 B W C K A M J Q O P U h.q.ha D E f N I;obtain C|C:=hf;exact ZiT 5 F M W V S R A B J O P Q E C I N;exact ZiT 6 F ef her C A M U h.q.ha B J f O Q P D N I;obtain C|C:=hf;exact ZiT 26 W M ef K A B V S O R P E Q C I N;exact ZmD 4 K A M B O C U S F P hw her E D R Q I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,j,m,f,x,g,n,S,d,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.q.hv.1
  have O:=h.so
  have P:=h.cz
  have Q:=h.bi
  have W:=h.q.ha
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step V
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,U,R⟩|⟨F,K,U,R⟩|⟨F,K,U⟩:=eqn;obtain E|E:=nu;exact ZeR 21 E O hs A S hL K I F P f W Q B C D N V;exact ZeR 16 S O hs j m s A hL K I P Q E F C D V;obtain E|E:=nu;exact ZeR 22 E O hs A S K R I F P f W Q B C D N V;exact ZeR 17 S O hs j m s A K R I P Q E F C D V;obtain E|E:=nu;exact ZeR 23 E O hs A S K R I F P f W Q B C D N V;exact ZeR 18 S O hs j m s A K R I P Q E F C D V;obtain E|E:=nu
  exact ZeR 19 A lmu E O hs n f S U I C J N W P Q B D;exact ZmD 18 h.q.hs S n x O hs rv A U F I P B Q D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZeR 20 F O hs y lmu hL A S o P f W Q B C D N J;exact ZeR 15 hk S O A rv lmu y F n C j o P B J Q D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.he.2
  have F:=h.q.hc
  have J:=h.cz
  have K:=h.q.hi
  have M:=h.q.hL
  have Q:=h.bi
  have S:=high.w2
  have U:=h.pay.pole.1
  have j:=h.q.he.1
  have n:=h.so
  have s:=h.q.hv.2
  have x:=h.q.ha
  have YA:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,YE⟩|⟨E,YE⟩|⟨E,YE⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨I,O,R,YG⟩|⟨I,O,R⟩|⟨I,O,R⟩|⟨I,O⟩|⟨I,O,R,YG⟩|⟨I,O,R⟩|⟨I,O,R,_⟩|⟨I,O⟩:=one;exact Zaa 5 C x I A n s hw YA hg;exact Zaa 12 C x I A n s hw YA hg;exact ZmD 1 hw la n I A yn av o U B O R F J YA hg C;obtain P|P:=ubS h.q.hp (by decide) (6);exact Zah 12 D I n YA A P s x C hg;obtain N|N:=ubS h.q.hp (by decide) (7);exact ZiT 24 n I la P A yn av o M B O F YA J C hg K;exact ZiT 7 I n A av o B M ay O F ie N j Q J E K
  obtain P|P:=ubS h.q.hp (by decide) (6);obtain N|N:=step53 i (0);exact ZiT 8 I A la o av yn x B YG O F D J C Q hg YA;exact ZmD 2 la n I A B o av yn YG O F x J D C hg N;exact ZiT 9 I n A av o B ay O YG F ie P j Q J E K;obtain P|P:=ubS h.q.hp (by decide) (5);obtain N|N:=step53 i (0);exact Zar 5 D I la A P x YA C hg N;obtain V|V:=ubS h.q.hp (by decide) (4);exact Zaj 5 D lm V s C x hg;obtain f|f:=step53 b (0);obtain YC|⟨YC,YL⟩:=h.cash67;exact ZiT 13 I yn n M B R o YC F V ie C J f E N
  exact ZiT 12 I yn n av A M B R V D E F J f C YC N;exact ZiT 14 I o av yn la A M V D B R F J hg f C N;obtain ⟨N,W⟩|N|⟨N,W,l,g⟩|⟨N,W,l,g⟩:=h.ueM high;exact ZiT 11 I n A av P D M B ay R F J E C Q N K;obtain V|⟨V,YT⟩:=h.cash67;exact ZmD 5 M B yn R o V F I J A ie P j Q N K E;exact ZmD 10 B M yn R F I J av V Q ie A P j N E K;obtain V|V:=ubS h.q.hp (by decide) (6);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay f W;obtain YC|YC:=step53 e (0);exact Zam 7 C I n ie YA A W hg V YC
  exact ZmD 3 M B n I R o N f F A W J P YC Q E K;exact ZiT 10 I A n M B ay R o N F ie V j J Q E K;exact ZiT 17 A I l n P B M ay R o N F C Q J E K;obtain ⟨P,m⟩|⟨P,m,YD,YB⟩|⟨P,m,YD,YB⟩|⟨P,m,YD,YB,YK⟩|⟨P,m,YD,YB,YK⟩:=h.ubv high;exact ZmD 23 S m I A lm ie av uv B ay O R F Q K J E;obtain N|N:=ubS h.q.hp (by decide) (4);exact Zaj 5 D lm N s C x hg;exact ZmD 6 m YD YB yn S I A lm N Q O R o P F J E;obtain ⟨N,W⟩|N|⟨N,W,l,g⟩|⟨N,W,l,g⟩:=h.ueM high;exact yk 8 P N;exact ZmD 20 YB yn O R o P F I Q S A lm K J N D E
  exact ZiT 27 ie m l g I A ay O R o P F J Q K W E;exact ZmD 19 g S I A lm B ay O R o P F J D Q K E;obtain N|N:=ubS h.q.hp (by decide) (5);exact Zak 20 C A m lm N ie s hg;exact ZmD 25 ay O R o P YB F I Q A lm ie C J N j E;exact ZmD 16 m YB I A lm ay O R o P F Q ie j J C E;obtain ⟨P,m⟩|P:=se E I;simp only at m;obtain ⟨N,W⟩|⟨N,W,l,g⟩|⟨N,W,l,g⟩|⟨N,W,l,g,YO⟩|⟨N,W,l,g,YO⟩:=h.ubv high;exact ZiT 23 h.pay.floor S W I A lm ie av uv Q B M ay O F J E;obtain V|V:=ubS h.q.hp (by decide) (5)
  obtain f|⟨f,YH,YJ,YI,YN,YM⟩:=h.vCases;exact ZiT 21 lm W g yn I l A S Q M O o N F J C E;exact Zch 11 D s S A V YH hg f;exact ZmD 7 W l g I A ie V M ay O o N F J Q K E;obtain V|V:=ubS h.q.hp (by decide) (5);obtain f|⟨f,YH,YJ,YI,YN,YM⟩:=h.vCases;exact ZmD 21 g yn I Q A lm W M O o N F V J D E f;exact ZaB 9 D A l S V hg f;obtain ⟨f,YH⟩|f|⟨f,YH,YJ,YI⟩|⟨f,YH,YJ,YI⟩:=h.ueM high;exact yk 8 N f;exact ZaC 22 K S W l A V E f;exact ZiT 20 A W YI I YJ ie V M ay O o N F J Q K E
  obtain YC|⟨YC,YL,YS,YR,YQ,YP⟩:=h.vCases;exact ZmD 9 K YI A I high.w5 Q ay O o N M V D F J YC E;exact yk 5 YH YL;exact ZmD 17 W g I A lm M ay O o N F Q ie j J C E;exact ZmD 17 W g I A lm M ay O o N F Q ie j J C E;exact ZmD 22 S h.pay.floor yn P A lm av s Q M o O F D J U E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain d|⟨d,YF⟩|d:=hb2 E;exact ZmD 14 d A la B yn av o U y M D YE YA J K C E;exact ZiT 15 d A la B yn av o U y YF D YE YA J K C E;exact ZmD 0 av yn d S A lm B y M o U YE D J Q E K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain d|⟨d,YF,YU⟩|d:=hb3 E;exact ZmD 15 d A la B yn av o U y M D cm YA J K C E;obtain ⟨P,m⟩|⟨P,m,YD,YB⟩|⟨P,m,YD,YB⟩|⟨P,m,YD,YB,YK⟩|⟨P,m,YD,YB,YK⟩:=h.ubv high;exact ZiT 25 n av la d yn A lm B y YF Q D J cm E P K;exact ZiT 16 d la YD A B yn y YF o P x cm YA J C E K;obtain N|N:=ubS h.q.hp (by decide) (15);exact ZaB 12 D A S m lm N x E;exact ZiT 18 A d yn YD n m N B y YF o P cm Q J E K;exact ZiT 19 A lm m d n ie B ay y YF o P cm J YA E C
  exact ZiT 19 A lm m d n ie B ay y YF o P cm J YA E C;exact ZiT 22 h.pay.floor av yn S d A lm Q B M y o U cm D J E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmD 24 S yn la A av lm B M cm y Q o YE D J U K
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBQ (z:wb9) (pay:∀ (d:Line53),ub6 .p 16 d -> 0<=T0 16 z d):qJs z:=by
 have h:=pay ⟨43407712,33862928,-21141229,8049874,16097373,-24147107,-6267350,712053,1926343,14431846,562704,3433550,-8463245,3429551,917976,0,798576⟩ ⟨by decide,by decide,by decide,zXK⟩
 dsimp only [qJs,holds,coords,qNW,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zPy:MixRules62 .aux 256 ⟨229767846,180279917,-276471664,59982684,196294102,-93669528,-88481149,-40651778,52564139,343631922,0,118713784,-52564009,4000000002,6860284,0,750157⟩ 1235357:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,s,uv,av,uk,ur,ue,yn,U,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.limit
  have D:=h.q.hc
  have E:=h.q.hv.2
  have G:=h.q.he.1
  have I:=h.q.hL
  have K:=h.bi
  have M:=h.q.hr
  have N:=h.cz
  have Q:=h.q.hv.1
  have n:=h.q.hi
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,R,O,kz,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,F,YD,W⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩:=cost
  obtain ⟨V,J,j,m⟩|⟨V,J,j,m,YC⟩:=uqn (mix) B (by decide);obtain P|P:=ubS h.q.hp (by decide) (0);obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZlC 13 o S K x O W m F R Q A P D M N;obtain YA|YA:=step53 i (0);exact ZlC 21 W m F B O Q ue D K A P C S U YA N;exact Zcs 0 hz.hw o B W m F R ez Q D ar M A U YA N;exact ZlC 20 h.b0 o B W m F R C P ez E A U D n N;exact ZlC 11 B o O R C re W YC F K n D A l U m;obtain ⟨V,J⟩|⟨V,J,j⟩:=uhz (mix) B (by decide);obtain P|⟨P,YB⟩|P:=h.noGPay
  exact Zae 9 G B P az o hz.hw h.b0 E Q;exact ZlC 16 E R B O hz.hw K C F J I M D G U P N;obtain ⟨S,f⟩|⟨S,f⟩|⟨S,f,g,d⟩|⟨S,f,g,d⟩|⟨S,f,g,d⟩|⟨S,f,g,d⟩|⟨S,f,g,d⟩:=h.ucJ;exact ZlC 16 E R B O hz.hw K C F J I M D G U S N;exact ZlC 12 B f F J I C R D K ez n s U uv l N;exact ZlC 27 hz.hw B C O R E K F J I D G s U l N;exact ZlC 22 F J I B K C O E R D s U G Q l N;exact ZlC 23 F J I B K C O E Q M D G s l U N;exact ZlC 14 E B O hz.hw K C F J I M D G s l U N;exact ZlC 14 E B O hz.hw K C F J I M D G s l U N
  exact ZlC 15 E R B O hz.hw K C F j I M D G A U J
  obtain ⟨V,J⟩:=ugc (mix) B (by decide);exact ZlC 17 E R B O hz.hw K C F J I M D G A U N
  obtain ⟨V,J⟩:=ugT (mix) B (by decide);obtain P|⟨P,YB⟩|P:=h.noGPay;exact Zaq 15 G B P az o hz.hw h.b0 E Q;exact ZlC 19 E R B O hz.hw K C F J I M D G U P N;exact ZlC 18 E R B O hz.hw K C F J I M D G A U N;obtain ⟨V,J,j⟩|⟨V,J,j⟩|⟨V,J⟩:=uqo (mix) B (by decide);exact ZlC 26 F j ez o K I C B x uk s A D n U N;exact ZlC 25 F j ez o K I C B x uk s A D n U J;exact ZlC 24 F J ez o K I C V x uk s A D n U N
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 Q S hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,V,n,j,d,o,g,m,R,ay,U,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.limit
  have F:=h.q.hi
  have I:=h.q.he.1
  have K:=h.q.hL
  have P:=h.cz
  have W:=h.so
  have f:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩:=cost
  obtain ⟨J,D⟩|⟨J,D,O⟩:=ulh (ucN mix hp) B (by decide);exact Zoq 25 f C W B D K V A E R U gr Q S I F P;exact Zoq 26 f C W B O K V A E R U gr Q S I F P
  obtain ⟨J,D,O⟩:=uet (ucN mix hp) B (by decide);obtain N|N:=hf;exact Zoq 27 f W B C O K V E S N F A R U I Q P;exact Zoq 11 B W N C O K j S f h.q.hv.1 h.q.ha A R U I Q P;obtain ⟨J,D,O⟩|⟨J,D⟩:=umh (ucN mix hp) B (by decide);obtain N|N:=hf;exact Zjn 0 f M W J O D V E S N F A R U I Q P;exact Zoq 12 J M j N W O S D f F A R U gr Q I P;exact Zjn 4 Q gr U M J E hw her S D K V A h.bi R F P
  obtain ⟨J,D⟩:=uqh (ucN mix hp) B (by decide);exact Zjn 2 Q gr U B E hw her S M D K V A h.bi R F P
  obtain ⟨J,D⟩:=uqi (ucN mix hp) B (by decide);exact Zjn 3 Q gr U B E hw her S C D K V A h.bi R F P
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev Q P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,g,V,x,W,l,j,o,s,O,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hc
  have F:=h.so
  have I:=h.cz
  have J:=h.q.hi
  have K:=h.bi
  have N:=h.limit
  have f:=h.q.hr
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=f;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;obtain S|S:=ubS h.q.hp (by decide) (134);exact Ztc 1 hs F hk C P S wx1 wx3 W hL A O D wx0 h.q.ha n Q I;exact Ztb 27 wx1 wx3 hL V C wx0 F K A Q hs P D J O S B I;exact Ztb 26 wx1 wx3 hL F K V hs N C P J A O wx0 D B Q I
  obtain C|C:=nu;exact Ztc 2 C F hs wx3 wx7 W wx1 K P wx0 D h.q.ha A O n Q B I;exact Ztc 0 wx3 wx7 wx1 F K V hs N C P J A O wx0 D B Q I;obtain C|C:=nu;exact Ztc 3 C F hs wx3 wx7 W wx1 K P wx0 D h.q.ha A O n Q B I;exact Ztc 4 wx3 wx7 wx1 F K V hs N C P J A O wx0 D B Q I;exact Zjn 7 wx2 wx5 wx0 F K j hs A N O D P J f E B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-1024+2*U67<=yW:=Zaf 5 y2 ur67;obtain U|U:=nu;exact Ztb 25 y71 w71 lmu U W o F hs P K J A O m f E B I;exact Ztb 24 y71 w71 lmu F K j hs U N P rv f A O m E B I
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,g,uv,av,uk,ur,ue,yn,W,ay,cm,rb⟩:=h.basics
  have B:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have F:=h.q.hv.1
  have M:=h.cz
  have N:=h.q.hi
  have O:=h.q.hL
  have Q:=high.w2
  have S:=h.so
  have f:=h.bi
  have j:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,s⟩|⟨K,s⟩|⟨K,s⟩:=h.bucket d
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY K;simp only[Main,ubq,auxSpec] at extra;obtain ⟨A,J,I,YA⟩|⟨A,J,I⟩|⟨A,J,I⟩|⟨A,J⟩|⟨A,J,I,YA⟩|⟨A,J,I⟩|⟨A,J,I,_⟩|⟨A,J⟩:=one
  obtain ⟨o,V,P,YG⟩:=wcn (extra) A (by decide);exact Zaa 9 F h.q.ha A B S h.q.hv.2 hw j d
  obtain ⟨o,V,P⟩:=wco (extra) A (by decide);exact Zaa 16 F h.q.ha A B S h.q.hv.2 hw j d
  obtain ⟨o,V,P⟩:=uqj (extra) A (by decide);exact Zoq 19 B n S A hw I P J E C W j av x d F M
  obtain ⟨o,V⟩:=uqk (extra) A (by decide);exact Zoq 13 A S B J V O n E j C W av F x d D M
  obtain ⟨o,V,P,YG⟩:=uql (extra) A (by decide);exact Zoq 14 A S B YA YG n J E j C W av F x d D M
  obtain ⟨o,V,P⟩:=uqm (extra) A (by decide);obtain R|R:=ubS h.q.hp (by decide) (89);exact Zoq 16 A S n B R I P O E j C W av F x d M;obtain ⟨m,YC⟩|m|⟨m,YC,YF,YH⟩|⟨m,YC,YF,YH⟩:=h.ueM high;exact Zoq 18 A av B S I P n O j E N W d m R D M;exact Zjn 5 I P O g A C E f W B m n R D N K M;obtain YB|YB:=ubS h.q.hp (by decide) (90);exact Zoq 17 A S n B YB I P O E j g x W F YC d M;exact Zoq 15 A S B I P O j d n E N g x W YB D M;exact Zoq 23 B YF A S I P O E N g x W j h.q.he.2 F d M
  obtain ⟨o,V,P,_⟩:=uiO (extra) A (by decide);obtain ⟨R,U⟩|⟨R,U,YE,YD⟩|⟨R,U,YE,YD⟩|⟨R,U,YE,YD,YI⟩|⟨R,U,YE,YD,YI⟩:=h.ubv high;exact Zjn 9 Q av A B l I P J W R E n D f K N M;obtain m|m:=ubS h.q.hp (by decide) (85);exact Zoq 24 l A f Q n m I P J E h.q.ha g x W d F M;exact Zjn 1 D B A U m n I P J E f g x W K N M;exact Zjn 6 high.w5 U l A Q n I P J g W E f x K N M;exact Zjn 8 U A B l I P J g W E n D f x K N M;exact Zjn 8 U A B l I P J g W E n D f x K N M
  obtain ⟨o,V⟩:=ued (extra) A (by decide);obtain ⟨R,U⟩|R:=se K A;simp only at U;exact Zjn 10 Q A B l V U O g C W E f K n D N M;exact Zjn 11 Q R B l J V O g C W E f K n D N M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zoq 20 B av S Q l y y2 O F f j C W s K D M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zoq 21 B av S Q l y y2 O F f j C W cm K D M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zoq 22 B av S Q l K y y2 O F f N C W s D M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xfo (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):xpn z:=by
 have h:=pay ⟨229767846,180279917,-276471664,59982684,196294102,-93669528,-88481149,-40651778,52564139,343631922,0,118713784,-52564009,4000000002,6860284,0,750157⟩ (1235357) ⟨by decide,by decide,by decide,zPy⟩
 dsimp only [xpn,holds,coords,xce,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qhW:EvenRules53 128 ⟨71768301,55442655,-76734023,25756310,18118014,-41662048,-25151322,4821241,6428441,66493290,0,-9642475,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,l,av,d,ur,ue,V,ya,Q,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.q.hc
  have C:=h.q.hi
  have D:=h.pay.pole.1
  have G:=h.bi
  have I:=h.q.hv.1
  have m:=h.so
  have g:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,j,M,kz,o,R,ar⟩:=h.noG hz
  obtain K|K|K:=cost
  obtain F|⟨F,P,U,S,YD,x⟩:=h.vCases;obtain L|⟨L,s,YC,YB,YA⟩:=h.uCases;obtain ⟨O,J⟩|⟨O,J⟩|⟨O,J,N,W⟩|⟨O,J,N,W⟩|⟨O,J,N,W⟩|⟨O,J,N,W⟩|⟨O,J,N,W⟩:=h.ucJ;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zbz 12 h.q.hs O V K M E L B G C I;exact Zbz 2 K O R m G L B Q E A C F;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zbz 11 h.q.hs D V K M E L B G C I;exact Zbz 1 K D J m G L Q B F E A C;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 A N E K J;exact Zbz 0 K D R m G L B Q E A C F
  obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 A N E K J;exact Zbz 0 K D R m G L B Q E A C F;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 A N E K J;exact Zbz 0 K D R m G L B Q E A C F;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 A N E K J;exact Zbz 4 D J R M E G n A L B Q F;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 A N E K J;exact Zbz 4 D J R M E G n A L B Q F;exact Zbz 7 s R K j B G d C Q A L F;exact Zbz 5 D V x B K m G kz n C F
  obtain ⟨F,P⟩|⟨F,P⟩|⟨F,P,U,S⟩|⟨F,P,U,S⟩|⟨F,P,U,S⟩|⟨F,P,U,S⟩|⟨F,P,U,S⟩:=h.ucJ;exact Zbz 6 F j K M hz.hw R V Q B G C I;exact Zbz 8 K f P h.limit j B Q G n l C un;exact Zbz 9 f K M R V F g Q B G C I;exact Zbz 9 f K M R V F g Q B G C I;exact Zbz 9 f K M R V F g Q B G C I;exact Zbz 10 f K M hz.hw R V F Q B G C I;exact Zbz 10 f K M hz.hw R V F Q B G C I;exact Zbz 3 o f V d K m G B n A C
 ·intro k r e w a H G c b v i p T u h lev hb0 C J hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,U,V,I,R,M,K,S,W,B,Q,L,m,j⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain D|D:=ubV hb0 (by decide) (0)
  obtain A|⟨A,P,F,O,N,E⟩:=h.vCases;exact Ztd 2 I C B K h.q.hc hw h.so h.q.hK h.bi h.q.hi h.q.he.1 A;exact Zst 26 D h.pay.pole.1 C B h.so h.b0 E h.q.hc F J A h.q.hi;exact Zst 20 h.so I C D hw M B L h.q.hc h.bi J h.q.he.2 h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,x,uk,ur,ue,V,ya,m,s,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have C:=h.q.hi
  have D:=h.q.hc
  have L:=h.so
  have M:=h.bi
  have N:=h.q.hv.1
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have f:=high.hi
  have S:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high.toHigh53
  obtain O|O:=ubV hb0 (by decide) (2)
  obtain E|E:=ubS h.q.hp (by decide) (51);obtain I|I:=step53 i (0);obtain K|K:=step53 e (0);exact Zan 6 N L Q O A h.q.ha I f E K;obtain F|⟨F,g⟩:=h.cash67;exact Zst 10 A V la L O W E F M s Q f K;obtain J|⟨J,YG,l,YF,YE⟩:=h.uCases;exact Zst 12 A F V la L O E J M s Q f K;exact Zar 19 h.q.he.2 Q L O A E I l N f;exact Zst 13 A W x V la O L s Q f S N I;obtain I|⟨I,n⟩|⟨I,n⟩|⟨I,n⟩:=h.bucket f;obtain K|⟨K,R⟩:=h.cash67;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Ztd 3 W K L M D A F m S E B I C;obtain J|J:=step53 k (77);exact Zst 25 f F W K L S D Q N E J B;exact Ztd 0 O f F E L S W K D M J C;obtain F|⟨F,g,d,YB,YA⟩:=h.uCases;obtain J|J:=ubS h.modT (by decide) (0);exact Zac 2 K J F;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztd 5 J L M F D A P m S E B I C;obtain U|U:=step53 k (77);exact Ztd 6 J f P L S F D Q N E U B;exact Ztd 1 O J f P E L S F D M U C;obtain J|J:=ubS h.q.hp (by decide) (52)
  exact Zst 23 C K L O A J uv D m Q N d f;exact Zst 27 O K A L M m D I uv F J B C;exact Zst 22 la W x V S L A O hw n Q I N;exact Zaa 24 N h.q.ha L A h.q.hv.2 O hw Q I;exact Zaa 25 N h.q.ha L A h.q.hv.2 O hw Q I;obtain E|⟨E,o⟩|⟨E,o⟩|⟨E,o⟩:=h.bucket f;obtain I|⟨I,n⟩:=h.cash67;obtain K|⟨K,R,YD,YI,YH,YC⟩:=h.vCases;obtain F|F|F:=high.step66 (0) C B h.pay.pole.1;exact Ztd 10 high.w2 V O F W D M S B I E K;exact Ztd 4 W I V O A j F D M C B E K;exact Ztd 9 O high.w5 j W I M C D m F B E K
  exact Zst 11 A h.pay.pole.1 O high.w2 YC V D M R S E C K;obtain K|⟨K,R,YD⟩:=h.fix;exact yk 6 I K;obtain F|⟨F,g,d,YB,YA⟩:=h.uCases;obtain J|J:=ubS h.q.hp (by decide) (42);exact Zst 14 j I O A J F D V E M h.q.hv.2 h.q.ha R;obtain P|P:=ubS h.modT (by decide) (0);exact Zac 2 I P F;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztd 8 P F D M O C A U m J B E R;exact Ztd 7 P O A j U F m D M C B E R;obtain J|J:=ubS h.q.hp (by decide) (43);exact Zst 21 S I M O j A J um D m E d R
  exact Zst 24 I um D m A O high.w5 M C J E B R;exact Zst 15 j W x V A la L M o E S B C;obtain I|I:=ubS h.modT (by decide) (750);exact Zst 16 j W x V A la L M s E S B C;obtain K|K:=ubS h.modT (by decide) (1684);exact Zst 18 j I x V A la L M s E S B C;exact Zst 19 j K x V A la L M s E S B C;exact Zst 17 j W x V A la L M s o S B C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qZR (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):xeo z:=by
 have h:=pay ⟨71768301,55442655,-76734023,25756310,18118014,-41662048,-25151322,4821241,6428441,66493290,0,-9642475,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qhW⟩⟩
 dsimp only [xeo,holds,coords,xdc,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qtE:JRulesB72 .e .psi 1024 ⟨2890143354,2890143354,-2837316061,586475202,1926948004,-2513423066,-440371027,0,4000000010,4000000010,51342310,743288458,-1058562203,4000000002,101170946,0,57632138⟩ 0 33797323:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hL
  have G:=h.q.he.2
  have I:=h.q.hi
  have J:=h.cz
  have K:=h.limit
  have M:=h.q.he.1
  have N:=h.q.hr
  have S:=h.pay.pos
  have f:=h.q.hv.2
  have g:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,R,P,kz,YE,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨B,F,YK,x⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩:=cost
  ·have U:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨YB,d,YG,YI⟩|⟨YB,d,YG,YI,YL⟩:=uqn (mix) B (by decide)
   ·obtain O|O:=ubS h.q.hp (by decide) (7)
    ·obtain Q|Q:=ubS h.q.hp (by decide) (0)
     ·obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain ⟨YC,o⟩|⟨YC,o⟩|⟨YC,o,l,YF⟩|⟨YC,o,l,YF⟩|⟨YC,o,l,YF⟩|⟨YC,o,l,YF⟩|⟨YC,o,l,YF⟩:=h.ucJ
       ·exact ZsI 26 h.q.hK R B P re S x U F D YC A I C J
       ·obtain YH|YH:=step53 i (0)
        ·exact ZsI 24 N B P R re S x U F m un A h.bi h.b0 C J
        ·exact ZsI 25 S x U F R ez D B hz.hw N g A C J YH
       ·exact Zab 21 G l Q B o
       ·exact Zab 21 G l Q B o
       ·exact Zab 21 G l Q B o
       ·exact Zab 21 G l Q B o
       ·exact Zab 21 G l Q B o
      ·exact ZfW 20 K j ya R B P re S x U F D g A I C J
     ·exact ZsI 23 h.b0 h.so B P R Q S x U F m g A I C J
    ·exact ZfX 6 uv B h.pay.floor az h.so m U x F ez O M I h.b0 A C J
   ·exact ZsI 22 YE B P R ue S x U F un I g A C YI
  ·have U:-2048<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨YB,d⟩|⟨YB,d,YG⟩:=uhz (mix) B (by decide)
   ·obtain ⟨O,n⟩|⟨O,n⟩|⟨O,n,YD,YA⟩|⟨O,n,YD,YA⟩|⟨O,n,YD,YA⟩|⟨O,n,YD,YA⟩|⟨O,n,YD,YA⟩:=h.ucJ
    ·exact ZfX 3 n h.pay.floor F U E av R B P N A M f C D J
    ·exact Zlx 27 B rb n U F K R m O E ez G I A C J
    ·exact ZfX 23 O m YA K B P I F U E M N A D C J
    ·exact ZfX 20 YA F U E B P K R G I m A D C J un
    ·exact ZfW 19 yn ya YA B YD P ue re m un F U E D A C J
    ·obtain Q|⟨Q,W⟩|Q:=h.noGPay
     ·exact Zae 11 M B Q az h.so hz.hw h.b0 f D
     ·exact yk 8 O Q
     ·obtain j|j|j|⟨j,YJ⟩|j|j|j:=h.zero67
      ·exact yk 8 O j
      ·exact gk 0 n j
      ·exact ZfX 21 O m j K B P I F U E N A M D C J
      ·exact ZfX 10 YJ K B P ue m un F U E D re N A C J
      ·exact ZfX 25 O YA j m U B P I F E M D A N C J
      ·exact ZfX 11 j K B P ue m un U F E re D A N C J
      ·exact ZfX 22 O m j K B P I U M F E D A N C J
    ·exact ZfX 7 P YA B F U E K R ez G I m A un C J
   ·exact ZsI 27 rb U F E m B P R um A ez M C D d
  ·have U:-4096<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨YB,d⟩:=ugc (mix) B (by decide)
   obtain O|⟨O,n⟩|O:=h.noGPay
   ·exact Zae 16 M B O az h.so hz.hw h.b0 f D
   ·exact ZfX 2 n h.pay.floor F U E av R B P N A M f C D J
   ·obtain ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩:=h.ucJ
    ·exact ZfX 5 W O U F E av R B P N f A M C J D
    ·exact ZfX 0 B O W U F E K R ez G I A m un C J
    ·exact ZfX 24 Q m V K B P I F U E M N A D C J
    ·exact ZfX 19 V F U E B P K R G I m A D C J un
    ·exact ZfX 12 N V B s P ue R F U E m A D un C J
    ·exact ZfX 15 O V B U E F K R ez G m A I un C J
    ·exact ZfX 8 P V B F U E K R ez G I m A un C J
  ·have U:-4096<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨YB,d⟩:=ugT (mix) B (by decide)
   obtain O|⟨O,n⟩|O:=h.noGPay
   ·exact Zaq 17 M B O az h.so hz.hw h.b0 f D
   ·exact ZfX 1 n h.pay.floor F U E av R B P N A M f C D J
   ·obtain ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩:=h.ucJ
    ·exact ZfX 4 W O U F E av R B P N f A M C J D
    ·exact ZfX 14 B O W U F E K R ez G I A m un C J
    ·exact ZfX 17 V K B P I F U E R M m un A C D J
    ·exact ZfX 18 V F U E B P K R G I m A D C J un
    ·exact ZfX 13 N V B s P ue R F U E m A D un C J
    ·exact ZfX 16 O V B U E F K R ez G m A I un C J
    ·exact ZfX 9 P V B F U E K R ez G I m A un C J
  ·have U:-4096<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨YB,d,YG⟩|⟨YB,d,YG⟩|⟨YB,d⟩:=uqo (mix) B (by decide)
   ·exact Zmx 0 uk m S F U E B YE kz ez A G I C J
   ·exact Zmx 1 uk m S F U E B YE kz ez A G I C d
   ·exact Zmx 2 uk m S F U E YB YE kz ez A G I C J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 Q U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,n,W,d,V,x,g,ue,j,m,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.pay.pos
  have N:=h.q.he.1
  have O:=h.cz
  have o:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-4096<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,P⟩|⟨C,D,P⟩|⟨C,D⟩:=cost
  obtain ⟨K,M⟩|⟨K,M,f⟩:=ulh (ucN mix hp) C (by decide);obtain J|J:=hf;exact Zor 8 lf h.pay.floor D V R F x h.q.hK J U h.q.hv.2 E B A O S Q;exact Zjo 24 C D h.so J I R F V s E o B j m A N O S Q;obtain J|J:=hf;exact Zpr 10 n K D h.so W U N R I F o A J E O S Q;exact Zjo 24 C D h.so J I R F V s E o B j m A N O S Q
  obtain ⟨K,M,f⟩:=uet (ucN mix hp) C (by decide);obtain J|J:=hf;exact Zpr 9 n C h.so W U N R I D F o A J E O S Q;exact Zjo 11 C h.so J I D R F V s E o B j m A N O S Q;obtain ⟨K,M,f⟩|⟨K,M⟩:=umh (ucN mix hp) C (by decide);exact Zpr 11 n ef P C W I R U her M o A gr E O S Q;exact Zor 6 h.pay.floor V P K hw U her gr R F W B A E O S Q
  obtain ⟨K,M⟩:=uqh (ucN mix hp) C (by decide);exact Zor 4 h.pay.floor V C hw U her gr P R F W B A E O S Q
  obtain ⟨K,M⟩:=uqi (ucN mix hp) C (by decide);exact Zor 5 h.pay.floor V C hw U her gr D R F W B A E O S Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,n,S,g,m,d,o,l,W,f,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.pay.pole.1
  have K:=h.q.hc
  have O:=h.cz
  have P:=h.so
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;exact ZjT 10 hs P I m S F B wx1 N hL Q wx0 E A C W f U K O;exact Zor 15 n S P hs j C N B wx1 hL Q A I wx0 E U K O;obtain I|I:=nu;exact ZjT 12 hs P I B wx3 N wx1 m h.q.hv.1 Q wx0 E F W f A C U K O
  exact Zor 16 n S P hs j C N B wx3 wx1 Q A I wx0 E U K O;obtain I|I:=nu;exact ZjT 11 hs P I m S F B wx3 N wx1 Q wx0 E A C W f U K O;exact Zor 17 n S P hs j C N B wx3 wx1 Q A I wx0 E U K O;obtain I|I:=nu;exact ZjT 9 B wx2 N lmu I P hs J Q W f j C F o x A E K O;exact Zpr 8 d S B h.q.hs hs wx2 N wx0 rv h.q.hr J A C E K O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-3072+3*U67<=yT:=Zaf 1 y um67
  have w71:-2048+2*U67<=yW:=Zaf 3 y2 ur67
  have N:=rest3 (by omega);norm_num[urn,eSpec] at N;obtain V|V:=nu;exact ZjT 13 h.q.hs y71 lmu P V hs B N m h.q.hv.1 Q E F W f A C O s J;exact Zor 7 P o S h.q.hs hs y71 lmu V rv N Q B A E C O s J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have F:=h.q.hv.1
  have K:=h.cz
  have N:=h.q.hi
  have O:=h.pay.pos
  have P:=h.q.hL
  have S:=high.w2
  have U:=h.pay.pole.1
  have o:=h.b0
  have x:=h.so
  have YL:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YE⟩|⟨I,YE⟩|⟨I,YE⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,M,R,g⟩|⟨C,M,R⟩|⟨C,M,R⟩|⟨C,M⟩|⟨C,M,R,g⟩|⟨C,M,R⟩|⟨C,M,R,_⟩|⟨C,M⟩:=one
   ·have V:-4096<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI,YO⟩:=wcn (extra) C (by decide)
    exact Zaa 11 F h.q.ha C B x h.q.hv.2 hw o hg
   ·have V:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI⟩:=wco (extra) C (by decide)
    exact Zaa 18 F h.q.ha C B x h.q.hv.2 hw o hg
   ·have V:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI⟩:=uqj (extra) C (by decide)
    exact Zjo 23 hw m x C B O R V M l U yn ya A o hg D K F
   ·have V:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC⟩:=uqk (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (460)
    ·exact Zjo 18 m x C B Q O M V P l o U A F yn ya D K hg
    ·exact Zor 9 l C B x s O M V P o A m Q E I N D K
   ·have V:-4096<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI,YO⟩:=uql (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (409)
    ·exact Zjo 19 m x C B Q O g V M l o U A F yn ya D K hg
    ·obtain ⟨J,W⟩|J|⟨J,W,d,j⟩|⟨J,W,d,j⟩:=h.ueM high
     ·exact Zor 1 C x l B O g V I M o m Q J A N D E K
     ·exact Zor 11 l s V O g C M A B J m Q E D K I N
     ·exact Zor 2 C J s x B m O g V M N o A E hg W D K
     ·exact Zor 3 B J s h.pay.floor d C x g V M m A D K o h.q.he.2 F hg
   ·have V:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI⟩:=uqm (extra) C (by decide)
    obtain Q|Q:=ubS h.q.hp (by decide) (358)
    ·obtain J|J:=step53 i (0)
     ·exact Zjo 12 C la B Q O R V P l U yn ya A J D F o K hg
     ·exact Zjo 21 l C s x B V O R P o A yn ya hg m F J D K
    ·obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zjo 22 l s V O R P C A B J ay m Q E D K I N
     ·exact Zjo 20 l C s x B m V O R P o A N J ya hg E D K
   ·have V:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI,_⟩:=uiO (extra) C (by decide)
    obtain ⟨Q,f⟩|⟨Q,f,YH,YA⟩|⟨Q,f,YH,YA⟩|⟨Q,f,YH,YA,YN⟩|⟨Q,f,YH,YA,YN⟩:=h.ubv high
    ·exact Zjo 25 S f h.pay.floor l C m lm B yn ya V R M A E D K I
    ·obtain J|J:=ubS h.q.hp (by decide) (341)
     ·exact Zjo 17 B Q s YA C S m J R V M yn ya A I D K F
     ·obtain ⟨n,YG⟩|n|⟨n,YG,YJ,YB⟩|⟨n,YG,YJ,YB⟩:=h.ueM high
      ·exact yk 8 Q n
      ·exact Zor 25 Q s YA R V M C A B n D m J E K N I
      ·obtain YF|YF:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Zac 13 ay YF YG
       ·obtain YM|YM:=step53 p (3389)
        ·exact Zor 20 Q f YH s YB C B J m R V M A D K I N
        ·exact Zjo 16 B Q s C f J m R V YM YF ya M A I D K N
      ·exact Zor 21 Q f YH s YB C B J m R V M A D K I N
    ·obtain J|J:=ubS h.q.hp (by decide) (341)
     ·exact Zor 10 l f YA C S lm B J R V M s un A I D K
     ·obtain ⟨n,YG⟩|n|⟨n,YG,YJ,YB⟩|⟨n,YG,YJ,YB⟩:=h.ueM high
      ·exact yk 8 Q n
      ·exact ZaB 0 N S f YH B J I n
      ·exact Zor 22 Q f YJ s YB C B J m R V M A D K I N
      ·exact Zor 12 YL Q f YB lm C S m s V R M A N I D K
    ·exact Zor 26 Q f s YA C B lm R V M A m F D E K I
    ·obtain J|J:=ubS h.q.hp (by decide) (341)
     ·exact Zak 26 F B f lm J m h.q.hv.2 hg
     ·exact Zor 24 Q s V R YA M C A B lm m N J D E K I
   ·have V:-4096<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC⟩:=ued (extra) C (by decide)
    obtain ⟨Q,f⟩|Q:=se I C
    ·simp only at f
     obtain ⟨J,W⟩|⟨J,W,d,j⟩|⟨J,W,d,j⟩|⟨J,W,d,j,YK⟩|⟨J,W,d,j,YK⟩:=h.ubv high
     ·exact Zjo 26 S W h.pay.floor l C m lm B yn ya V f P A E D K I
     ·exact Zor 18 J W s j B C S V f P N A E F I D K
     ·exact Zor 13 YL J W j lm C S m s V f P A N I D K
     ·exact Zor 27 J W s j C B lm f V P A m F D E K I
     ·obtain n|n:=ubS h.q.hp (by decide) (342)
      ·exact Zor 27 J W s j C B lm f V P A m F D E K I
      ·obtain YF|YF:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2)
       ·exact Zad 16 E B W n YF ay I
       ·exact Zor 23 J s V j P f B C YL m N A n D E K I
    ·obtain ⟨J,W⟩|⟨J,W,d,j⟩|⟨J,W,d,j⟩|⟨J,W,d,j,YK⟩|⟨J,W,d,j,YK⟩:=h.ubv high
     ·exact Zjo 27 S W h.pay.floor l Q m lm B yn ya V M P A E D K I
     ·exact Zor 19 J W s j B Q S V M P N A E F I D K
     ·exact Zor 14 YL J W j lm Q S m s V M P A N I D K
     ·exact Zmy 0 J W s j Q B lm M V P A m F D E K I
     ·exact Zmy 0 J W s j Q B lm M V P A m F D E K I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   exact Zjo 13 B x S V O l yn ya y P o A N U E F K YE I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   exact Zjo 14 B x S V O l yn ya y P o A N U E F K cm I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   exact Zjo 15 B x S I V O l yn ya y P o A N U E F K YE
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VlJ (z:wb9) (J:ℚ) (b:J+4096<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 1024 d C E -> 0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jAM z:=by
 have h:=pay ⟨2890143354,2890143354,-2837316061,586475202,1926948004,-2513423066,-440371027,0,4000000010,4000000010,51342310,743288458,-1058562203,4000000002,101170946,0,57632138⟩ (0) (33797323) ⟨by decide,by decide,by decide,qtE⟩
 dsimp only [jAM,holds,coords,jdn,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (135189292:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zYr:Rules53 .f 32 ⟨54964378,51799440,-49837925,17395962,23595301,-40991123,-11139159,0,5008467,62958924,0,6228040,-12524751,0,1513339,812897,134427⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,d,W,R,s,av,f,x,j,n,o,ay,cm,g⟩:=h.basics
  have A:=h.q.hv.1
  have C:=h.q.hi
  have D:=h.q.hc
  have J:=h.q.he.2
  have O:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,S,M,l,U,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨E,B,I,G⟩|⟨E,B⟩|⟨tn71,B⟩:=cost
  obtain ⟨F,K⟩|⟨F,K⟩|⟨F,K,N,Q⟩|⟨F,K,N,Q⟩|⟨F,K,N,Q⟩|⟨F,K,N,Q⟩|⟨F,K,N,Q⟩:=h.ucJ;obtain P|P:=ubS h.q.hp (by decide) (0);exact Znn 7 h.so S E M V G I B O D F C A;exact Znn 6 E h.so G S W I B D h.b0 F P J C;obtain P|P:=ubS h.q.hp (by decide) (0);exact Znn 10 h.q.hs F R E M V G I B O D A C;exact Znn 9 h.so F R E M P G I B O D A C;exact Zcc 11 E F R K N M G I B O D A J C;exact Zcc 11 E F R K N M G I B O D A J C;exact Zcc 11 E F R K N M G I B O D A J C;exact Zcc 11 E F R K N M G I B O D A J C
  exact Zcc 11 E F R K N M G I B O D A J C;exact Znn 11 hz.hw B E j M h.q.hX h.q.hL O D A h.pay.pole.1 C
  have tf:4*(k-r+w)<= -32:=(by omega);exact Znn 8 h.so f R B tf U h.q.hX h.q.hL D h.b0 m C J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 C D hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,P,I,F,N,V,J,O,Q,K,M,U,E,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside C hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  exact ZfI 1 A h.so J h.q.hK h.q.hX h.q.hL h.b0 E D her gr C h.pay.pole.1 h.q.hi;exact ZfI 2 I ef h.so F A h.q.hX h.q.hL h.b0 E D h.q.he.1 gr C h.q.hi
 ·intro k r e w a H G c b v i p T u z L xT yT h lev Q U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,S,j,f,d,m,g,V,W,ay,n,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.so
  have O:=h.b0
  have o:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step Q
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,F⟩|⟨C,F,K,P⟩|⟨C,F,K,P⟩|⟨C,F,K⟩:=eqn;obtain E|E:=nu;obtain R|R:=ubS h.q.hp (by decide) (16);exact ZhJ 15 N hk E R h.q.he.2 F hX hL I f B C O V W o Q;exact ZpB 16 hk C E f S N F hX hL I O U J R A D;exact ZmC 10 j hk S N F hX hL I O U A E D C Q;obtain E|E:=nu;exact ZhJ 16 E hk N P K F f C I B D o O V W Q A;exact ZmC 11 j hk S N P K F I O U A E D C Q;obtain E|E:=nu;exact ZhJ 17 E hk N P K F f C I B D o O V W Q A
  exact ZmC 12 j hk S N P K F I O U A E D C Q;exact ZkE 27 hk N K F C I O B m U A h.q.hr J D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZhJ 18 h.q.hs y xmu lmu C N hk m S B n D O V W J A;exact ZmC 2 hk N y xmu lmu C m rv h.q.hr O B n J D A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,m,uk,ur,ue,l,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hv.1
  have J:=h.q.he.1
  have N:=h.pay.pole.1
  have Q:=high.w2
  have R:=h.q.hL
  have S:=h.so
  have V:=h.b0
  have W:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain M|⟨M,n⟩|⟨M,n⟩|⟨M,n⟩:=h.bucket d
  specialize one M;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,D,K,f⟩|⟨B,D,K⟩|⟨B,D,K⟩|⟨B,D⟩|⟨B,D,K,f⟩|⟨B,D,K⟩|⟨B,D,K,_⟩|⟨B,D⟩:=one;exact Zaa 6 I h.q.ha B A S h.q.hv.2 hw V d;exact Zaa 13 I h.q.ha B A S h.q.hv.2 hw V d;exact ZpB 19 A j S B hw K F D C m N l ya V d I;exact ZpB 15 B S A D F R m C N E I V l ya d J;obtain O|O:=ubS h.q.hp (by decide) (12);exact ZpB 20 la S B O A f K D C m N V l ya I d;obtain P|P:=step53 k (19);exact ZmC 6 m B A o S j O f K D C M V P I;obtain x|⟨x,YD⟩:=h.cash67
  exact ZfI 0 S x o B O j W f K D C M P E;exact ZmC 5 S m A B O j f V K D M C x P E;obtain O|O:=ubS h.q.hp (by decide) (11);obtain P|P:=step53 e (0);exact Zam 17 I B S j V A h.q.ha d O P;exact ZmC 7 m B A la S o E K D R C I d V P;exact ZmC 8 m B A o S K D R C V j M O J E;obtain ⟨O,U⟩|⟨O,U,s,YA⟩|⟨O,U,s,YA⟩|⟨O,U,s,YA,YC⟩|⟨O,U,s,YA,YC⟩:=h.ubv high;exact ZmC 14 Q m B A g K F j J D C W O M E;obtain P|P:=ubS h.q.hp (by decide) (10);exact ZpB 23 O s o W B Q A P K F D C d l ya I;obtain x|x:=step53 p (79)
  exact ZmC 3 A O s o B U P j K F D W C M E;exact ZmC 3 A O s o B U P j K F D W C M E;exact ZmC 13 high.w5 g O o A B Q U K F D W C M E;obtain P|P:=ubS h.q.hp (by decide) (11);exact ZmC 17 O U o W B A g P j K F d D C I;exact ZfI 3 O o K F D B high.w5 P j J W C M E;exact ZmC 16 O U o B A g K F j J D C W M E;obtain ⟨O,U⟩|O:=se M B;simp only at U;obtain P|⟨P,YE⟩:=h.cash67;exact ZmC 4 g P o B A Q j U F R C W J E M;exact ZmC 15 Q m B A g U F R j J C W P M E;exact ZmC 9 m g o O A Q j D F R C W J E M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpB 17 A S Q y F R m l ya V n M N J E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpB 18 A S Q y F R m l ya V cm M N J E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YB|YB:=ubV hb0 (by decide) (26);exact ZpB 21 YB m S Q A g y F R V l ya n N E J;exact ZpB 22 YB m cm S Q A g y F R V l ya N E J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSo (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):xu2 z:=by
 have h:=pay ⟨54964378,51799440,-49837925,17395962,23595301,-40991123,-11139159,0,5008467,62958924,0,6228040,-12524751,0,1513339,812897,134427⟩ ⟨by decide,by decide,by decide,zYr⟩
 dsimp only [xu2,holds,coords,xFu,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zXr:Rules53 .p 32 ⟨925701,925701,20,-19069,158060,-138852,-19116,21270,23007,277764,34859,48174,-75159,481,4987,5444,6500⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,av,uk,ur,ue,m,ya,W,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hv.1
  have C:=h.q.hc
  have F:=h.q.hL
  have G:=h.q.hX
  have J:=h.cz
  have N:=h.q.hi
  have R:=h.q.he.2
  have U:=h.q.he.1
  have j:=h.q.hv.2
  have d:=h.q.hr
  have l:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,n,f,kz,s,o,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨E,D,K,Q⟩|⟨E,D,K,Q,YB⟩|⟨E,D⟩|⟨E,D,K⟩|⟨E,D⟩|⟨E,D,K⟩|⟨E,D,K⟩|⟨E,D⟩:=cost
  obtain I|⟨I,x⟩:=h.cash67;obtain ⟨M,O⟩|⟨M,O⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩:=h.ucJ;exact yk 8 I M;obtain YA|⟨YA,YC⟩:=h.neg hz;exact Zlc 6 d h.q.hs I B m E re V J D K Q C A N;exact Zlc 7 d I YA B m E V J re D K Q C A N;exact Zlc 13 W I S B E O m V J D K Q C A R N;exact Zlc 13 W I S B E O m V J D K Q C A R N;exact Zlc 13 W I S B E O m V J D K Q C A R N;exact Zlc 14 I P V f E O o J D K Q C A W B N;exact Zlc 1 h.so I P f o E O V J D K A Q W C h.b0 B
  exact Zlc 4 d h.q.hs m E n J D K Q C A un I B N;exact Zlc 5 d h.q.hs m E n Q D K YB C A h.pay.pole.1 un B N;obtain I|⟨I,x⟩|I:=h.noGPay;obtain ⟨M,O⟩|⟨M,O⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩:=h.ucJ;exact Zlc 10 o I O E f n J m W F G D C A U B;exact ZsL 20 E I M V J O l F G D C W A g j B;exact Zlc 11 o P I f E hz.hw V M J F G D C A W B;exact ZsL 24 I M V P E J F G D C W g l d j B;exact ZsL 22 I P E S o g V M J F G D C A W B;exact ZsL 21 I P E V M l J F G D C A W g j B
  exact ZsL 23 I P E V M l J F G D C A W g j B;exact ZsL 27 h.pay.floor o x E f n J m W F G D A C U B;obtain M|⟨M,O⟩:=h.cash67;exact ZsL 26 h.pay.floor I E f o V M J F G D C A W U B;exact Zlc 0 h.so J O o E f F G D A C W h.b0 un U N B;exact ZsL 25 h.pay.floor E f D F G K C m h.q.ha A n V h.pay.pole.1 U B;exact Zlc 12 rb h.pay.floor V n o E f J F G D C W U j B;exact Zlc 3 av uk W B m V J E s F D K C A R N;exact Zlc 2 av uk W B m V E s D F G K C A R N;obtain I|⟨I,x⟩:=h.cash67
  exact Zlc 8 h.q.hK I B m V J D E s F G C A R N;exact Zlc 9 x D av E uk s J F G C W B A I R N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 O s hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,W,f,N,U,Q,j,V,m,M,S,R,P,o⟩:=h.basics
  have C:=h.pay.pos
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  exact ZlF 13 Q D N h.cz A h.pay.floor M h.q.ha h.q.hL J h.q.hK C P gr O E I;exact ZlF 21 h.b0 Q R h.so A M N D h.cz h.q.hL J F C P gr O E I;obtain K|K:=hf;exact ZlF 20 h.b0 Q R h.so B M N D h.cz J A F C P E K O I;exact ZlF 19 h.b0 Q ef B K M N D h.cz J A F C P gr O E I;exact ZlF 4 h.pay.floor Q D N P B gr hw h.cz h.q.hL J A M h.q.ha C E I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,W,o,U,d,f,g,R,n,j,m,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have E:=h.pay.pole.1
  have J:=h.q.hc
  have P:=h.cz
  have V:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step S
  specialize eqn O;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,K⟩|⟨I,K,N,Q⟩|⟨I,K,N,Q⟩|⟨I,K,N⟩:=eqn;obtain F|F:=nu;exact Zte 11 hs hk F P hL hX K J R U V A I C E S B D;exact Zte 7 U j hs R hk B W P hL hX K J A F I C S D;obtain F|F:=nu;exact Zte 12 hs hk F P K N Q J R U V A I C E S B D;exact Zte 8 U j hs R hk B W P K N Q J A F I C S D;obtain F|F:=nu;exact Zte 13 hs hk F P K N Q J R U V A I C E S B D;exact Zte 9 U j hs R hk B W P K N Q J A F I C S D;obtain F|F:=nu
  exact Zte 10 P lmu xmu F S N hk hs f W R J V A B E C D;exact ZlF 25 f hs B R hk W P I K N J A O C h.q.hr D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact Zte 6 U hs hk I W P lmu y xmu hX A R m C B V O D;exact Zte 14 h.q.hs B R hk P lmu xmu y I f h.q.hr A m O C E D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,x,uk,ur,ue,o,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have C:=h.pay.pos
  have F:=h.q.hX
  have J:=h.q.he.1
  have K:=h.q.hi
  have M:=h.q.hc
  have N:=h.cz
  have Q:=h.q.hL
  have W:=high.w2
  have f:=h.q.ha
  have j:=h.q.hv.2
  have l:=h.b0
  have YG:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,U⟩|⟨E,U⟩|⟨E,U⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,I,O,YA⟩|⟨D,I,O⟩|⟨D,I,O⟩|⟨D,I⟩|⟨D,I,O,YA⟩|⟨D,I,O⟩|⟨D,I,O,_⟩|⟨D,I⟩:=one;exact Zaa 6 A f D B h.so j hw l hg;exact Zaa 13 A f D B h.so j hw l hg;exact ZlF 9 x la V o ie h.so B D hw N F I O M C l hg A;exact ZlF 8 x la V D B N Q F I M C o f l A hg J K;obtain P|P:=ubS h.q.hp (by decide) (12);exact ZlF 14 x V N I O YA o M C la D B P h.q.he.2 f l A hg;obtain R|R:=step53 e (0);exact ZlF 17 l x h.so D B o V N I O YA M C E P ie A K
  exact ZlF 11 x A D B o ay V N I O YA M C E P R K;obtain P|P:=ubS h.q.hp (by decide) (11);obtain R|R:=ubS h.q.hp (by decide) (10);exact Zah 22 h.q.he.2 D h.so l B R j f A hg;obtain YE|YE:=step53 e (0);exact Zam 17 A D h.so ie l B f hg P YE;exact ZlF 18 l x h.so D B o V A N Q I O M C E R YE K;exact ZlF 12 x A D B o ay V N Q I O M C E P J K;obtain ⟨P,n⟩|⟨P,n,YD,d⟩|⟨P,n,YD,d⟩|⟨P,n,YD,d,YI⟩|⟨P,n,YD,d,YI⟩:=h.ubv high;obtain R|⟨R,YB⟩:=h.cash67;exact yk 6 P R
  exact ZlF 26 YG A YB h.pay.floor D B s N F I O ay M un K J E;exact ZlF 3 s P YD d D n B o V N F I O A M K E;obtain ⟨R,YB⟩|R|⟨R,YB,YH,YF⟩|⟨R,YB,YH,YF⟩:=h.ueM high;exact yk 8 P R;exact ZlF 24 n V P d W s D B N I F O M o h.q.he.2 R E;exact ZlF 2 B P V YF D YH N F I O M ay n A YB K E;exact ZlF 5 h.pay.floor YF B D YG ie j V P N F I C O M ay E;exact ZlF 27 YG P V d D B s N F I O ay M ie J A E;exact ZlF 27 YG P V d D B s N F I O ay M ie J A E;obtain ⟨P,n⟩|P:=se E D;simp only at n
  exact ZlF 15 x W V o h.pay.floor D B s N Q F I M ie j E A;exact ZlF 16 x W V o h.pay.floor P B s N Q F I M ie j E A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨S,m⟩|⟨S,m,YC,g⟩|⟨S,m,YC,g⟩|⟨S,m,YC,g,YJ⟩|⟨S,m,YC,g,YJ⟩:=h.ubv high;exact ZlF 0 B m W o s x N Q F y U E C A S J K;exact ZlF 22 A V S N g Q F y B s U E C o ya J K;exact Ztf 0 g B s m x o ya N Q F y U E C V un K;exact ZlF 1 B A g m s V S N Q F y U E C ay J K;exact ZlF 1 B A g m s V S N Q F y U E C ay J K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain S|⟨S,m,YC⟩|S:=hb3 E;exact ZlF 10 x la V S B N Q F y C o cm f l A E J K;exact ZlF 7 x S W V A N m YC y o C cm s E f J K;exact ZlF 6 h.pay.floor W V x o S B s ie N Q F C y cm E A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlF 23 N h.pay.floor Q F W s cm y o x V U C h.pay.pole.1 J A K
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vak (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):jah z:=by
 have h:=pay ⟨925701,925701,20,-19069,158060,-138852,-19116,21270,23007,277764,34859,48174,-75159,481,4987,5444,6500⟩ ⟨by decide,by decide,by decide,zXr⟩
 dsimp only [jah,holds,coords,jyB,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
