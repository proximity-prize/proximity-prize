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
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
private theorem _lCa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCa hc ha h
private theorem _l0az {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0az hc ha hz h
private theorem _l0a {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0a hc ha h
theorem uCKY (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F620 z:=by
 exact (le_refl (0:ℚ))
theorem uCKZ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F621 z:=by
 have h:=pay ⟨79093719,70559115,-82484051,20125319,46883760,-67005235,-13888995,0,3981901,100000000,1563155,-16493538,-26893871,0,2810331,0,557214⟩ (1262421) (770099) ⟨by decide,by decide,by decide,uDFR⟩
 dsimp only [F621,holds,coords,R621,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfs (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F622 z:=by
 have h:=pay ⟨100000000,743197,-100000000,25758401,43523760,-68538964,-41722583,1533115,14425452,-100000000,2094201,-342983,743197,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE6⟩⟩
 dsimp only [F622,holds,coords,R622,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F623 z:=
 let d:Line53:=⟨100000000,89540093,-100000000,37788357,31890703,-24793410,-12393616,181974,8597890,0,0,100000000,-28913616,6437242,2798128,1235230,239183⟩
 _lCa 1 d 798146 (by decide +kernel) ha (pay d 798146 ⟨by decide,by decide,by decide,uBDN⟩)
theorem uAw4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤T0 16 z d+C*z.mix):F624 z:=by
 exact (le_refl (0:ℚ))
theorem uAw5 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F625 z:=by
 have h:=pay ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩ ⟨by decide,by decide,by decide,uBYa⟩
 dsimp only [F625,holds,coords,R625,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤T0 16 z d+C*z.mix):F626 z:=by
 exact (le_refl (0:ℚ))
theorem uCKb (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F627 z:=by
 exact (le_refl (0:ℚ))
theorem uCKc (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F628 z:=by
 exact (le_refl (0:ℚ))
theorem uAft (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F629 z:=by
 have h:=pay ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,uDd6⟩
 dsimp only [F629,holds,coords,R629,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤T0 16 z d+C*z.mix):F630 z:=by
 have h:=pay ⟨100000000,100000000,-87284435,20540448,51583919,-34908307,-22473345,0,6852195,0,1312203,13937816,-21078494,0,1766442,0,1578877⟩ (0) ⟨by decide,by decide,by decide,uDDv⟩
 dsimp only [F630,holds,coords,R630,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfu (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F631 z:=by
 have h:=pay ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩ ⟨by decide,by decide,by decide,uDdz⟩
 dsimp only [F631,holds,coords,R631,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F632 z:=by
 exact (le_refl (0:ℚ))
theorem uAfv (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F633 z:=by
 exact (le_refl (0:ℚ))
theorem uAw9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F634 z:=by
 exact (le_refl (0:ℚ))
theorem uCKd (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 16 d C E → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F635 z:=by
 exact (le_refl (0:ℚ))
theorem uAxA (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤T0 16 z d):F636 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAxB (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F637 z:=by
 have h:=pay ⟨100000000,91261270,-93218092,13954377,59987183,-73888950,-15004896,0,4964278,100000000,2278173,8988877,-29991160,9807940,1870579,1171851,3218159⟩ ⟨by decide,by decide,by decide,uDC0⟩
 dsimp only [F637,holds,coords,R637,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxC (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F638 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDq⟩⟩
 dsimp only [F638,holds,coords,R638,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F639 z:=by
 exact (le_refl (0:ℚ))
theorem uATq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤T0 32 z d+C*z.mix):F640 z:=by
 have h:=pay ⟨100000000,36321,-100000000,39222822,43421807,-24249544,-24515989,0,1206950,0,0,100000000,-21407886,0,2558809,0,1277727⟩ (0) ⟨by decide,by decide,by decide,uDE8⟩
 dsimp only [F640,holds,coords,R640,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤T0 64 z d+C*z.mix):F641 z:=by
 have h:=pay ⟨93987912,78175786,-94690744,16082723,60680476,-76712616,-23465828,0,8435891,100000000,1849385,2661879,-22980224,0,138843,2180100,1790242⟩ (0) ⟨by decide,by decide,by decide,uDFe⟩
 dsimp only [F641,holds,coords,R641,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKe (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F642 z:=by
 have h:=pay ⟨90550324,86052022,-100000000,22684834,58584155,-81265156,-14479619,0,1244466,0,1885231,-22048435,-32114002,0,3333730,0,948110⟩ (1195931) (771938) ⟨by decide,by decide,by decide,uDFS⟩
 dsimp only [F642,holds,coords,R642,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxE (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤T0 16 z d+C*z.mix):F643 z:=by
 exact (le_refl (0:ℚ))
theorem uCKf (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F644 z:=by
 have h:=pay ⟨89402542,82503627,-96244615,18321558,59875131,-78192737,-14691559,0,3599065,100000000,1820479,-18226627,-32433274,0,2972448,0,1853250⟩ (0) (974948) ⟨by decide,by decide,by decide,uDCl⟩
 dsimp only [F644,holds,coords,R644,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKg (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F645 z:=by
 exact (le_refl (0:ℚ))
theorem uCKh (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F646 z:=by
 exact (le_refl (0:ℚ))
theorem uCKi (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F647 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,44093359,38759206,-58519236,-14451793,8586676,16119957,100000000,0,-16964145,-32788107,9300712,2206456,1282871,1445515⟩ ⟨by decide,by decide,by decide,uDFk⟩
 dsimp only [F647,holds,coords,R647,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKj (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F648 z:=by
 exact (le_refl (0:ℚ))
theorem uAxF (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤T0 16 z d):F649 z:=by
 exact (le_refl (0:ℚ))
theorem uAfx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤T0 512 z d+C*z.mix):F650 z:=by
 have h:=pay ⟨98390600,9398961,-100000000,-2466063,78692710,-76189888,-12872973,0,100000000,-100000000,3329032,5048770,-34585941,100000000,1850411,1931526,2413395⟩ (0) ⟨by decide,by decide,by decide,uDEI⟩
 dsimp only [F650,holds,coords,R650,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKk (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F651 z:=by
 have h:=pay ⟨97085010,85971782,-100000000,20074279,61200040,-81271575,-14462094,0,2076701,0,1887288,-18174797,-33085541,0,3090529,0,798099⟩ (1610211) (975989) ⟨by decide,by decide,by decide,uDCh⟩
 dsimp only [F651,holds,coords,R651,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKl (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤T0 128 z d+C*z.mix):F652 z:=by
 have h:=pay ⟨100000000,100000000,-99061122,20887467,59545996,-80432067,-15794174,0,2403230,99059726,1469008,100000000,-31988729,681,3102974,0,1648761⟩ (790712) ⟨by decide,by decide,by decide,uDD7⟩
 dsimp only [F652,holds,coords,R652,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxG (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F653 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,30045186,51701168,-81718148,0,0,28501581,-100000000,1238667,100000000,-48052305,100000000,2814207,702877,2331188⟩ ⟨by decide,by decide,by decide,uDEf⟩
 dsimp only [F653,holds,coords,R653,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKm (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F654 z:=by
 have h:=pay ⟨96237471,85213773,-100000000,21492168,59726171,-81216258,-12306544,0,1510279,0,1901389,-14938683,-35927066,8226371,3428152,13267,757757⟩ (2562020) (726) ⟨by decide,by decide,by decide,uDD5⟩
 dsimp only [F654,holds,coords,R654,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤T0 2048 z d+C*z.mix):F655 z:=by
 exact (le_refl (0:ℚ))
theorem uAfy (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F656 z:=by
 have h:=pay ⟨92823160,67259726,-100000000,17036912,62904547,-79907763,-17983629,0,46291751,-390,2238274,3355646,-30356472,100000000,1260321,2428531,3020803⟩ ⟨by decide,by decide,by decide,uDEq⟩
 dsimp only [F656,holds,coords,R656,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F657 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAfz (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F658 z:=by
 exact (le_refl (0:ℚ))
theorem uAxJ (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F659 z:=by
 have h:=pay ⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩
 dsimp only [F659,holds,coords,R659,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKn (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F660 z:=
 let d:Line53:=⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩
 _l0az 1 d 1583910 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩)
theorem uAxK (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤T0 1024 z d+C*z.mix):F661 z:=by
 exact (le_refl (0:ℚ))
theorem uAf0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F662 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCKo (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F663 z:=by
 have h:=pay ⟨99599660,84814770,-100000000,24014053,57181462,-81184793,-13183858,0,2184775,99989279,1909150,-13462547,-35374244,9264939,3478973,1212551,209192⟩ (2668388) (12064) ⟨by decide,by decide,by decide,uDD6⟩
 dsimp only [F663,holds,coords,R663,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxL (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F664 z:=by
 exact (le_refl (0:ℚ))
theorem uCKp (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F665 z:=by
 have h:=pay ⟨95622417,84315658,-100000000,19416398,61747117,-81154035,-13874250,0,2990407,99990520,1918632,-10173546,-34729399,0,3429239,0,482133⟩ (2022163) (1145732) ⟨by decide,by decide,by decide,uDEH⟩
 dsimp only [F665,holds,coords,R665,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxM (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F666 z:=by
 exact (le_refl (0:ℚ))
theorem uCKq (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F667 z:=by
 exact (le_refl (0:ℚ))
theorem uCKr (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F668 z:=by
 exact (le_refl (0:ℚ))
theorem uCKs (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F669 z:=by
 exact (le_refl (0:ℚ))
theorem uCKt (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F670 z:=by
 exact (le_refl (0:ℚ))
theorem uCKu (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F671 z:=
 let d:Line53:=⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩)
theorem uCKv (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F672 z:=by
 have h:=pay ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩
 dsimp only [F672,holds,coords,R672,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKw (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F673 z:=by
 exact (le_refl (0:ℚ))
theorem uAxN (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤T0 128 z d+C*z.mix):F674 z:=by
 have h:=pay ⟨100000000,91444028,-100000000,13366494,68498256,-81813063,-23003476,0,7626990,-9899733,2272375,3384029,-26084948,47799,125312,3186157,1806424⟩ (0) ⟨by decide,by decide,by decide,uDC4⟩
 dsimp only [F674,holds,coords,R674,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75ei296k91:JRulesB72 .e .psi 256 ⟨85117823,85117823,-59301857,12294964,47013985,-59308808,-9652372,0,3918039,103986151,1409826,18680775,-26045660,383068,2475771,0,1322147⟩ 160231 820493:=by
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
  rcases cost with ⟨D,I,YL,g⟩|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩
  ·have f:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YD,O,d,YB⟩|⟨YD,O,d,YB,YK⟩
   ·rcases ubS h.q.hp (by decide) (11) with V|V
    ·rcases ubS h.q.hp (by decide) (0) with N|N
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·rcases h.ucJ with ⟨S,s⟩|⟨S,s⟩|⟨S,s,YC,YJ⟩|⟨S,s,YC,YJ⟩|⟨S,s,YC,YJ⟩|⟨S,s,YC,YJ⟩|⟨S,s,YC,YJ⟩
       ·linarith only[A,B,E,C,K,m,re,j,R,YE,D,I,g,YB,f,S]
       ·linarith only[A,B,E,K,m,re,l,n,j,R,YE,D,I,g,YB,f]
       ·linarith only[A,Q,D,N,s,YC]
       ·linarith only[A,Q,D,N,s,YC]
       ·linarith only[A,Q,D,N,s,YC]
       ·linarith only[A,Q,D,N,s,YC]
       ·linarith only[A,Q,D,N,s,YC]
      ·linarith only[A,B,E,C,K,m,x,J,re,ya,j,R,D,I,g,YB,f,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with P|P
      ·linarith only[A,B,E,YG,YF,K,m,x,n,ez,j,D,I,g,YB,f,N]
      ·linarith only[A,B,E,YG,YF,K,m,x,n,ez,j,D,I,g,YB,f,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (16) with N|N
     ·linarith only[A,B,E,YG,YF,K,h.pay.floor,n,uv,ay,ez,az,D,I,g,YB,f,V,N]
     ·linarith only[A,B,Q,E,YG,YF,K,h.pay.floor,n,uv,ya,ez,D,I,g,YB,f,V,N]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
    ·linarith only[A,B,E,m,x,l,ue,j,R,YE,D,I,g,YB,YK,f]
    ·linarith only[A,B,E,m,x,J,l,ue,ya,j,R,D,I,g,YB,YK,f,V]
  ·have f:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YD,O⟩|⟨YD,O,d⟩
   ·rcases h.noGPay with V|⟨V,YI⟩|V
    ·linarith only[A,G,C,YA,YG,YF,az,hz.hw,D,V]
    ·linarith only[A,B,F,G,C,M,K,h.pay.floor,yn,ya,ez,j,R,D,I,O,f,YI]
    ·rcases h.ucJ with ⟨N,W⟩|⟨N,W⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩
     ·linarith only[A,B,F,G,C,YA,K,av,yn,ya,j,R,D,I,O,f,V,W]
     ·linarith only[A,B,F,Q,E,K,J,l,n,ez,j,D,I,O,f,V,W]
     ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,U]
     ·rcases h.zero67 with P|P|P|⟨P,YH⟩|P|P|P
      ·linarith only[A,N,P]
      ·linarith only[A,W,P]
      ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,P]
      ·linarith only[A,B,F,E,C,M,K,J,l,n,ue,R,D,I,O,f,YH]
      ·linarith only[A,B,F,E,C,M,K,n,yn,ya,R,D,I,O,f,N,U,P]
      ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,P]
      ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,P]
     ·rcases h.zero67 with P|P|P|⟨P,YH⟩|P|P|P
      ·linarith only[A,N,P]
      ·linarith only[A,W,P]
      ·linarith only[A,B,F,G,E,C,M,K,n,R,D,I,O,f,N,U,P]
      ·linarith only[A,B,F,E,C,M,K,l,n,ue,R,D,I,O,f,U,P]
      ·linarith only[A,B,F,G,E,C,K,n,yn,ya,R,D,I,O,f,N,o,P]
      ·linarith only[A,B,F,G,E,C,M,K,n,R,D,I,O,f,N,U,P]
      ·linarith only[A,B,F,G,E,C,M,K,n,R,D,I,O,f,N,U,P]
     ·rcases h.zero67 with P|P|P|⟨P,YH⟩|P|P|P
      ·linarith only[A,N,P]
      ·linarith only[A,W,P]
      ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,P]
      ·linarith only[A,B,F,E,C,M,K,J,l,n,ue,R,D,I,O,f,YH]
      ·linarith only[A,B,F,G,E,C,M,K,n,R,D,I,O,f,N,U,P]
      ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,P]
      ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,P]
     ·rcases h.neg hz with P|⟨P,YH⟩
      ·rcases h.zero67 with S|S|S|⟨S,s⟩|S|S|S
       ·linarith only[A,N,S]
       ·linarith only[A,W,S]
       ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,S]
       ·linarith only[A,B,F,E,C,M,K,J,n,R,D,I,O,f,N,P,s]
       ·linarith only[A,B,F,G,E,C,M,K,n,R,D,I,O,f,N,U,S]
       ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,S]
       ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,S]
      ·rcases h.zero67 with S|S|S|⟨S,s⟩|S|S|S
       ·linarith only[A,N,S]
       ·linarith only[A,W,S]
       ·linarith only[A,B,F,G,E,M,K,J,l,n,j,D,I,O,f,P,S]
       ·linarith only[A,B,F,E,M,K,J,l,n,ue,j,D,I,O,f,P,s]
       ·linarith only[A,B,F,G,E,M,K,l,n,yn,ya,j,D,I,O,f,P,S]
       ·linarith only[A,B,F,E,M,K,J,l,n,ue,j,D,I,O,f,P,S]
       ·linarith only[A,B,F,E,M,K,J,l,n,ue,j,D,I,O,f,P,S]
   ·rcases h.noGPay with V|⟨V,YI⟩|V
    ·linarith only[A,G,C,YA,YG,YF,az,hz.hw,D,V]
    ·linarith only[A,B,F,G,C,M,h.pay.floor,yn,ya,ez,j,R,D,I,O,d,f,YI]
    ·rcases h.ucJ with ⟨N,W⟩|⟨N,W⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩
     ·linarith only[A,B,F,G,C,YA,av,yn,ya,j,R,D,I,O,d,f,V,W]
     ·linarith only[A,B,F,Q,E,J,l,n,ez,j,D,I,O,d,f,V,W]
     ·linarith only[A,B,F,G,E,C,M,J,n,R,D,I,O,d,f,N,U]
     ·linarith only[A,B,F,Q,E,C,J,l,n,j,R,D,I,O,d,f,U]
     ·linarith only[A,B,F,C,l,n,ue,yn,ya,j,R,D,I,O,d,f,o,U]
     ·linarith only[A,B,F,Q,E,J,l,n,ez,j,D,I,O,d,f,V,U]
     ·linarith only[A,B,F,Q,E,J,l,n,ez,j,D,I,O,d,f,V,U]
  ·have f:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,O⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with V|⟨V,YI⟩|V
   ·linarith only[A,G,C,YA,YG,YF,az,hz.hw,D,V]
   ·linarith only[A,B,F,G,C,M,K,h.pay.floor,av,ez,j,R,D,I,O,f,YI]
   ·rcases h.ucJ with ⟨N,W⟩|⟨N,W⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩|⟨N,W,o,U⟩
    ·linarith only[A,B,F,G,C,YA,M,K,av,j,R,D,I,O,f,V,W]
    ·linarith only[A,B,F,Q,E,K,J,l,n,ez,j,D,I,O,f,V,W]
    ·linarith only[A,B,F,G,E,C,M,K,J,n,R,D,I,O,f,N,U]
    ·linarith only[A,B,F,Q,E,C,K,J,l,n,j,R,D,I,O,f,U]
    ·linarith only[A,B,F,C,K,l,n,ue,yn,ya,j,R,D,I,O,f,o,U]
    ·linarith only[A,B,F,Q,E,K,J,l,n,ez,j,D,I,O,f,V,U]
    ·linarith only[A,B,F,Q,E,K,J,l,n,ez,j,D,I,O,f,V,U]
  ·have f:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,O⟩:=ugT (mix) D (by decide)
   linarith only[A,B,F,G,C,K,um,n,rb,ez,j,R,D,I,O,f]
  ·have f:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YD,O,d⟩|⟨YD,O,d⟩|⟨YD,O⟩
   ·linarith only[A,B,F,Q,E,YG,YF,K,m,n,uk,ez,YE,D,I,d,f]
   ·linarith only[A,B,F,Q,E,YG,YF,m,n,uk,ez,YE,D,I,O,d,f]
   ·rcases ubS h.q.hp (by decide) (63) with V|V
    ·linarith only[A,C,ez,YE,YD,V]
    ·linarith only[A,B,F,E,YG,YF,K,m,n,uk,ez,kz,YE,I,O,f,V]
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
  have S:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨B,F⟩|⟨B,F⟩|⟨B,F,f⟩|⟨B,F,f⟩|⟨B,F⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨R,O⟩|⟨R,O,P⟩
   ·rcases hf with K|K
    ·rcases ubV hb0 (by decide) (-49) with n|n
     ·linarith only[A,E,V,D,h.q.hK,M,I,h.pay.floor,m,uk,j,x,lf,F,O,S,K,n]
     ·linarith only[A,E,V,D,M,I,h.pay.floor,un,m,uk,j,s,x,F,O,S,K,n]
    ·linarith only[A,E,J,D,N,Q,W,M,C,I,m,g,l,j,s,B,F,O,S,K]
   ·rcases hf with K|K
    ·linarith only[A,E,J,D,Q,W,M,C,um,o,j,s,x,F,R,P,S,K]
    ·linarith only[A,E,J,D,N,Q,W,M,C,I,m,g,l,j,s,B,F,P,S,K]
  ·obtain ⟨R,O,P⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with K|K
   ·linarith only[A,E,J,D,Q,W,M,C,um,o,j,s,x,B,F,P,S,K]
   ·rcases h.far1 s more B with n|n
    ·rcases ubS h.q.hp (by decide) (140) with YA|YA
     ·linarith only[A,E,V,N,Q,W,M,C,o,m,g,l,j,s,B,F,P,S,K,YA]
     ·rcases h.bucket s with U|⟨U,d⟩|⟨U,d⟩|⟨U,d⟩
      ·linarith only[A,h.q.hc,E,J,D,Q,W,M,C,o,m,x,B,F,P,S,K,YA,U]
      ·linarith only[A,E,J,D,N,Q,W,M,C,o,m,g,l,B,F,P,S,K,U,d]
      ·linarith only[A,E,J,D,N,Q,W,M,C,o,m,g,l,j,B,F,P,S,K,U]
      ·linarith only[A,E,J,D,N,Q,W,M,C,o,m,g,l,B,F,P,S,K,U,d]
    ·linarith only[A,E,J,D,N,Q,W,M,C,o,m,g,l,j,B,F,P,S,K,n]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨R,O,P⟩|⟨R,O⟩
   ·linarith only[A,J,D,Q,M,C,um,o,j,s,x,ef,gr,B,f,O,P,S]
   ·linarith only[A,E,D,h.q.hv.2,M,I,h.pay.floor,o,m,j,x,hw,gr,her,f,R,O,S]
  ·obtain ⟨R,O⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,E,V,D,M,I,h.pay.floor,o,m,j,x,hw,gr,her,B,f,O,S]
  ·obtain ⟨R,O⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,E,V,D,M,I,h.pay.floor,o,m,j,x,hw,gr,her,B,F,O,S]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=g;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step j with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with I|I
    ·rcases ubS h.q.hp (by decide) (134) with S|S
     ·linarith only[A,K,E,W,Q,P,N,B,f,m,n,o,j,hs,hL,wx0,wx1,wx3,O,I,S]
     ·linarith only[A,K,C,E,Q,P,N,B,f,m,V,hs,hL,J,wx0,wx1,wx3,O,I,S]
    ·linarith only[A,K,C,E,Q,P,N,B,f,s,j,V,hs,hL,wx0,wx1,wx3,O,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,E,W,Q,P,N,B,F,m,n,o,j,hs,wx0,wx1,wx3,wx7,O,I]
    ·linarith only[A,K,C,E,Q,P,N,B,f,s,j,V,hs,wx0,wx1,wx3,wx7,O,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,E,W,Q,P,N,B,F,m,n,o,j,hs,wx0,wx1,wx3,wx7,O,I]
    ·linarith only[A,K,C,E,Q,P,N,B,f,s,j,V,hs,wx0,wx1,wx3,wx7,O,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,E,g,Q,P,N,B,F,m,x,hs,rv,lmu,J,wx2,wx5,O,I]
    ·rcases uca nuq with S|⟨S,YA⟩
     ·linarith only[A,K,C,E,Q,P,N,B,f,s,V,hs,J,wx0,wx2,wx5,O,I,S]
     ·linarith only[A,K,E,g,h.q.hs,N,B,F,x,ue,V,hs,J,wx0,wx2,wx5,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with U|U
   ·linarith only[A,C,E,W,Q,P,N,B,F,m,n,o,d,hs,hL,lmu,J,y71,w71,O,U]
   ·rcases uca nuq with I|⟨I,YB⟩
    ·linarith only[A,C,E,Q,P,N,B,l,f,d,V,hs,lmu,J,y71,w71,O,U,I]
    ·linarith only[A,E,g,h.q.hs,N,B,F,x,d,V,hs,rv,J,y71,w71,O,U,I]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,P,U,YE⟩|⟨D,P,U⟩|⟨D,P,U⟩|⟨D,P⟩|⟨D,P,U,YE⟩|⟨D,P,U⟩|⟨D,P,U,_⟩|⟨D,P⟩
   ·have W:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨g,V,m,YC⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,E,YH,YJ,j,n,hg,hw,B,D]
   ·have W:0≤yJ:=by clear * - jm D;omega
    obtain ⟨g,V,m⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,E,YH,YJ,j,n,hg,hw,B,D]
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,V,m⟩:=uqj (extra) D (by decide)
    linarith only[A,F,E,j,n,N,K,h.pay.pole.1,av,yn,ya,hg,l,hw,B,D,P,U,m,W]
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,V⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (115) with S|S
    ·rcases step53 e (0) with O|O
     ·linarith only[A,E,YJ,j,n,hg,l,B,D,S,O]
     ·rcases ubS h.q.hp (by decide) (114) with R|R
      ·linarith only[A,YI,E,YH,YJ,j,n,hg,B,D,R]
      ·rcases h.vCases with YB|⟨YB,YL,YN,YK,YW,YV⟩
       ·linarith only[A,F,M,J,j,n,N,K,o,av,B,I,D,P,V,W,O,R,YB]
       ·linarith only[A,YI,hg,B,D,S,YL,YK]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with O|O
     ·linarith only[A,F,M,C,J,j,n,N,K,o,av,l,B,I,D,P,V,W,S]
     ·linarith only[A,F,M,C,J,E,j,n,N,K,um,o,ya,hg,B,D,P,V,W,O]
   ·have W:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨g,V,m,YC⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with S|S
    ·rcases step53 i (0) with O|O
     ·linarith only[A,F,E,j,N,K,o,av,yn,ya,hg,B,la,D,P,YE,YC,W,S,O]
     ·linarith only[A,F,E,j,n,N,K,o,av,yn,ya,hg,l,B,D,P,YE,YC,W,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with O|O
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·rcases ubS h.q.hp (by decide) (103) with YB|YB
       ·linarith only[A,F,C,J,N,K,o,av,ay,l,B,I,D,P,YE,YC,W,S,R]
       ·linarith only[A,F,C,J,N,h.pay.floor,o,av,ay,l,B,I,D,P,YE,YC,W,R,YB]
      ·linarith only[A,F,C,J,E,j,n,N,K,o,av,ya,hg,B,D,P,YE,YC,W,R]
     ·linarith only[A,F,C,J,E,j,n,N,K,um,o,ya,hg,B,D,P,YE,YC,W,O]
   ·have W:0≤yJ:=by clear * - jm D;omega
    obtain ⟨g,V,m⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (89) with S|S
    ·rcases step53 i (0) with O|O
     ·linarith only[A,YI,E,YJ,j,hg,B,la,D,S,O]
     ·linarith only[A,F,M,E,j,n,N,K,o,av,yn,ya,hg,l,B,D,U,m,W,O]
    ·rcases h.ueM high with ⟨O,f⟩|O|⟨O,f,YD,x⟩|⟨O,f,YD,x⟩
     ·linarith only[A,F,M,C,J,j,n,N,K,av,l,B,I,D,U,m,W,S,O]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·linarith only[A,F,M,C,J,N,K,o,av,l,B,I,D,U,m,W,S,O]
      ·linarith only[A,ya,O,R]
     ·rcases ubS h.q.hp (by decide) (90) with R|R
      ·linarith only[A,F,M,J,E,j,n,N,K,o,hg,B,D,U,m,W,O,f,R]
      ·linarith only[A,F,M,C,J,j,n,N,K,o,l,I,D,U,m,W,O,R]
     ·linarith only[A,F,M,YI,J,E,j,n,N,h.pay.floor,o,hg,B,D,U,m,W,O,YD]
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,V,m,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨S,s⟩|⟨S,s,YG,YF⟩|⟨S,s,YG,YF⟩|⟨S,s,YG,YF,YT⟩|⟨S,s,YG,YF,YT⟩
    ·linarith only[A,F,C,N,h.pay.floor,av,yn,ya,l,B,Q,lm,I,D,P,U,m,W,s]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·rcases step53 p (834) with R|R
      ·rcases step53 i (0) with YB|YB
       ·linarith only[A,E,YJ,D,YG,YF,O,R,YB]
       ·linarith only[A,F,YH,N,o,yn,ya,l,B,I,D,P,U,m,W,S,s,YF,YB]
      ·linarith only[A,F,N,un,o,av,yn,ya,hg,B,lm,D,P,U,m,W,YG,O,R]
     ·rcases h.ueM high with ⟨R,YP⟩|R|⟨R,YP,YS,YO⟩|⟨R,YP,YS,YO⟩
      ·linarith only[A,S,R]
      ·linarith only[A,F,C,J,N,o,l,B,I,D,P,U,m,W,S,YF,O,R]
      ·linarith only[A,F,J,N,o,l,B,I,D,P,U,m,W,S,s,O,YP,YO]
      ·linarith only[A,F,J,N,o,l,B,I,D,P,U,m,W,S,s,YG,O,YO]
    ·rcases h.vCases with O|⟨O,f,YD,x,YM,Yf⟩
     ·rcases ubS h.q.hp (by decide) (85) with R|R
      ·linarith only[A,F,N,o,yn,ya,B,lm,I,D,P,U,m,W,S,s,YF,O,R]
      ·linarith only[A,F,J,N,o,B,YR,I,D,P,U,m,W,S,s,YF,O,R]
     ·linarith only[A,YI,J,Q,YG,O,f]
    ·linarith only[A,F,C,E,N,o,l,B,lm,I,D,P,U,m,W,S,s,YF]
    ·linarith only[A,F,C,E,N,o,l,B,lm,I,D,P,U,m,W,S,s,YF]
   ·have W:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨g,V⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨S,s⟩|S
    ·simp only at s
     rcases h.ubv high with ⟨O,f⟩|⟨O,f,YD,x⟩|⟨O,f,YD,x⟩|⟨O,f,YD,x,YM⟩|⟨O,f,YD,x,YM⟩
     ·linarith only[A,F,M,C,N,h.pay.floor,av,yn,ya,l,B,Q,lm,I,D,V,s,W,f]
     ·linarith only[A,F,M,C,J,E,N,o,B,Q,I,D,V,s,W,O,f,x]
     ·rcases ubS h.q.hp (by decide) (85) with R|R
      ·linarith only[A,F,M,N,un,o,av,B,Q,lm,I,D,V,s,W,f,x,R]
      ·rcases h.ueM high with ⟨YB,YL⟩|YB|⟨YB,YL,YN,YK⟩|⟨YB,YL,YN,YK⟩
       ·linarith only[A,O,YB]
       ·linarith only[A,J,B,Q,I,f,YD,R,YB]
       ·linarith only[A,F,M,J,N,o,l,B,I,D,V,s,W,O,f,R,YN,YK]
       ·linarith only[A,F,M,J,N,o,l,Q,YR,lm,I,D,V,s,W,O,f,YK]
     ·linarith only[A,F,M,C,E,N,o,l,B,lm,I,D,V,s,W,O,f,x]
     ·rcases ubS h.q.hp (by decide) (85) with R|R
      ·linarith only[A,E,YH,hg,l,B,lm,f,R]
      ·linarith only[A,F,M,C,J,N,o,l,B,lm,I,D,V,s,W,O,x,R]
    ·rcases h.ubv high with ⟨O,f⟩|⟨O,f,YD,x⟩|⟨O,f,YD,x⟩|⟨O,f,YD,x,YM⟩|⟨O,f,YD,x,YM⟩
     ·linarith only[A,F,M,C,N,h.pay.floor,av,yn,ya,l,B,Q,lm,I,P,V,S,W,f]
     ·linarith only[A,F,M,C,J,E,N,o,B,Q,I,P,V,S,W,O,f,x]
     ·linarith only[A,F,M,J,N,o,l,Q,YR,lm,I,P,V,S,W,O,f,x]
     ·linarith only[A,F,M,C,E,N,o,l,B,lm,I,P,V,S,W,O,f,x]
     ·linarith only[A,F,M,C,E,N,o,l,B,lm,I,P,V,S,W,O,f,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases hb2 I with d|⟨d,YQ⟩|d
   ·linarith only[A,M,C,J,E,j,n,N,K,o,av,yn,ya,B,I,YA,y,y2,W,d]
   ·linarith only[A,C,J,E,j,n,N,K,o,av,yn,ya,B,I,YA,y,y2,W,d,YQ]
   ·rcases h.ubv high with ⟨g,V⟩|⟨g,V,m,YC⟩|⟨g,V,m,YC⟩|⟨g,V,m,YC,YU⟩|⟨g,V,m,YC,YU⟩
    ·linarith only[A,M,C,N,h.pay.floor,av,yn,ya,l,B,Q,lm,I,YA,y,y2,W,d,V]
    ·linarith only[A,M,C,J,E,N,o,B,Q,I,YA,y,y2,W,d,g,V,YC]
    ·linarith only[A,M,J,N,o,l,Q,YR,lm,I,YA,y,y2,W,d,g,V,YC]
    ·linarith only[A,M,C,E,N,o,l,B,lm,I,YA,y,y2,W,d,g,V,YC]
    ·linarith only[A,M,C,E,N,o,l,B,lm,I,YA,y,y2,W,d,g,V,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases hb3 I with d|⟨d,YQ,Yj⟩|d
   ·linarith only[A,M,C,J,E,j,n,N,K,h.pay.pole.1,av,yn,ya,cm,B,I,y,y2,W,d]
   ·linarith only[A,C,J,j,n,N,K,o,av,yn,ya,cm,Q,lm,I,y,y2,W,d,YQ]
   ·linarith only[A,M,C,N,h.pay.floor,o,av,yn,ya,cm,l,B,Q,lm,I,y,y2,W,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases ubV hb0 (by decide) (26) with d|d
   ·linarith only[A,M,C,J,j,n,N,K,o,av,yn,ya,B,Q,lm,I,YA,y,y2,W]
   ·linarith only[A,M,C,J,j,n,N,K,o,av,yn,ya,cm,B,Q,lm,y,y2,W,d]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5197j (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5197 z:=by
 have h:=pay ⟨85117823,85117823,-59301857,12294964,47013985,-59308808,-9652372,0,3918039,103986151,1409826,18680775,-26045660,383068,2475771,0,1322147⟩ (160231) (820493) ⟨by decide,by decide,by decide,jet75ei296k91⟩
 dsimp only [F5197,holds,coords,R5197,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3281972:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75e355k56:JRulesB72 .e .psi 512 ⟨4000000500,4000000500,-3999999980,824415225,2676397482,-3500812568,-610483229,0,229590892,1232778744,71010162,1032957096,-1472972983,2427107,141298505,0,79994385⟩ 0 46957403:=by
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
  rcases cost with ⟨D,F,YM,g⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·have S:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YD,j,YH,YL⟩|⟨YD,j,YH,YL,YN⟩
   ·rcases ubS h.q.hp (by decide) (3) with n|n
    ·rcases ubS h.q.hp (by decide) (0) with N|N
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
      ·rcases h.ucJ with ⟨s,d⟩|⟨s,d⟩|⟨s,d,YB,YG⟩|⟨s,d,YB,YG⟩|⟨s,d,YB,YG⟩|⟨s,d,YB,YG⟩|⟨s,d,YB,YG⟩
       ·linarith only[A,C,G,B,h.q.hs,K,V,l,f,P,D,F,g,S,s]
       ·linarith only[A,C,G,h.q.hK,K,V,l,x,m,f,P,D,F,g,S]
       ·linarith only[A,Q,D,N,d,YB]
       ·linarith only[A,Q,D,N,d,YB]
       ·linarith only[A,Q,D,N,d,YB]
       ·linarith only[A,Q,D,N,d,YB]
       ·linarith only[A,Q,D,N,d,YB]
      ·rcases step53 e (0) with s|s
       ·linarith only[A,C,K,V,YA,x,ya,f,ar,hz.hw,D,F,g,S,N,J,s]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YK|YK
        ·linarith only[A,C,G,B,K,V,YA,l,f,P,D,F,g,S,s]
        ·linarith only[A,Q,B,I,ya,ez,N,YK]
     ·linarith only[A,C,G,YJ,YI,K,V,YA,m,ez,f,D,F,g,S,N]
    ·linarith only[A,C,G,W,YJ,YI,K,V,m,uv,ez,D,F,g,S,n]
   ·linarith only[A,C,G,B,V,YA,l,f,P,YF,D,F,g,YL,S]
  ·have S:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YD,j⟩|⟨YD,j,YH⟩
   ·rcases h.noGPay with n|⟨n,YE⟩|n
    ·linarith only[A,O,B,W,YJ,YI,az,hz.hw,D,n]
    ·linarith only[A,C,E,W,K,h.pay.floor,l,ez,f,P,az,hz.hw,D,F,S,YE]
    ·rcases h.ucJ with ⟨N,R⟩|⟨N,R⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩
     ·linarith only[A,C,E,W,K,l,ez,f,P,az,hz.hw,D,F,S,n,R]
     ·linarith only[A,C,E,Q,G,K,I,x,m,ez,f,D,F,S,n,R]
     ·linarith only[A,C,E,O,G,B,K,I,x,m,f,P,D,F,S,U]
     ·rcases h.zero67 with J|J|J|⟨J,YC⟩|J|J|J
      ·linarith only[A,N,J]
      ·linarith only[A,R,J]
      ·linarith only[A,C,E,O,G,B,M,K,I,m,P,D,F,S,N,J]
      ·linarith only[A,C,E,O,G,B,K,I,x,m,f,P,D,F,S,YC]
      ·linarith only[A,C,E,G,B,K,x,m,f,P,hz.hw,D,F,S,U,J]
      ·linarith only[A,C,E,O,G,B,K,I,x,m,f,P,D,F,S,J]
      ·linarith only[A,C,E,O,G,B,K,I,x,m,f,P,D,F,S,J]
     ·linarith only[A,C,E,B,M,K,l,x,m,ue,P,D,F,S,o,U]
     ·rcases h.zero67 with J|J|J|⟨J,YC⟩|J|J|J
      ·linarith only[A,N,J]
      ·linarith only[A,R,J]
      ·linarith only[A,C,E,O,G,B,M,K,I,m,P,D,F,S,N,J]
      ·linarith only[A,C,E,B,M,K,I,l,x,m,ue,P,D,F,S,YC]
      ·linarith only[A,C,E,G,B,M,K,m,P,hz.hw,D,F,S,N,U,J]
      ·linarith only[A,C,E,B,M,K,I,l,x,m,ue,P,D,F,S,J]
      ·linarith only[A,C,E,G,B,M,K,I,m,P,hz.hw,D,F,S,N,J]
     ·rcases h.zero67 with J|J|J|⟨J,YC⟩|J|J|J
      ·linarith only[A,N,J]
      ·linarith only[A,R,J]
      ·linarith only[A,C,E,O,G,B,M,K,I,m,P,D,F,S,N,J]
      ·linarith only[A,C,E,B,M,K,I,l,x,m,ue,P,D,F,S,YC]
      ·linarith only[A,C,E,G,B,M,K,m,P,hz.hw,D,F,S,N,U,J]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
       ·linarith only[A,C,E,G,B,M,K,x,m,ue,ay,P,D,F,S,J,s]
       ·linarith only[A,C,E,B,M,K,I,m,ya,ez,P,D,F,S,N,J,s]
      ·linarith only[A,C,E,O,G,B,M,K,I,m,P,D,F,S,N,J]
   ·rcases h.noGPay with n|⟨n,YE⟩|n
    ·linarith only[A,O,B,W,YJ,YI,az,hz.hw,D,n]
    ·linarith only[A,C,E,W,h.pay.floor,l,ez,f,P,az,hz.hw,D,F,j,S,YE]
    ·rcases h.ucJ with ⟨N,R⟩|⟨N,R⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩
     ·linarith only[A,C,E,W,l,ez,f,P,az,hz.hw,D,F,j,S,n,R]
     ·linarith only[A,C,E,Q,G,I,x,m,ez,f,D,F,j,S,n,R]
     ·linarith only[A,C,E,O,G,B,I,x,m,f,P,D,F,j,S,U]
     ·linarith only[A,C,E,Q,G,B,I,x,m,f,P,D,F,j,S,U]
     ·linarith only[A,C,E,B,M,l,x,m,ue,P,D,F,j,S,o,U]
     ·rcases h.zero67 with J|J|J|⟨J,YC⟩|J|J|J
      ·linarith only[A,N,J]
      ·linarith only[A,R,J]
      ·linarith only[A,C,E,O,G,B,M,I,m,P,D,F,j,S,N,J]
      ·linarith only[A,C,E,B,M,I,l,x,m,ue,P,D,F,j,S,YC]
      ·linarith only[A,C,E,G,B,M,m,P,hz.hw,D,F,j,S,N,U,J]
      ·linarith only[A,C,E,B,M,I,l,x,m,ue,P,D,F,j,S,J]
      ·linarith only[A,C,E,G,B,M,I,m,P,hz.hw,D,F,j,S,N,J]
     ·rcases h.zero67 with J|J|J|⟨J,YC⟩|J|J|J
      ·linarith only[A,N,J]
      ·linarith only[A,R,J]
      ·linarith only[A,C,E,O,G,B,M,I,m,P,D,F,j,S,N,J]
      ·linarith only[A,C,E,B,M,I,l,x,m,ue,P,D,F,j,S,YC]
      ·linarith only[A,C,E,G,B,M,m,P,hz.hw,D,F,j,S,N,U,J]
      ·linarith only[A,C,E,B,M,I,l,x,m,ue,P,D,F,j,S,J]
      ·linarith only[A,C,E,O,G,B,M,I,m,P,D,F,j,S,N,J]
  ·have S:-2048≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,j⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with n|⟨n,YE⟩|n
   ·linarith only[A,O,B,W,YJ,YI,az,hz.hw,D,n]
   ·linarith only[A,C,E,W,K,h.pay.floor,l,ez,f,P,az,hz.hw,D,F,S,YE]
   ·rcases h.ucJ with ⟨N,R⟩|⟨N,R⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩|⟨N,R,o,U⟩
    ·linarith only[A,C,E,W,K,l,ez,f,P,az,hz.hw,D,F,S,n,R]
    ·linarith only[A,C,E,Q,G,K,I,x,m,ez,f,D,F,S,n,R]
    ·linarith only[A,C,E,O,G,B,K,I,x,m,f,P,D,F,S,U]
    ·linarith only[A,C,E,Q,G,B,K,I,x,m,f,P,D,F,S,U]
    ·linarith only[A,C,E,B,M,K,l,x,m,ue,P,D,F,S,o,U]
    ·linarith only[A,C,E,Q,G,K,I,x,m,ez,f,D,F,S,n,U]
    ·linarith only[A,C,E,Q,G,K,I,x,m,ez,f,P,D,F,S,U]
  ·have S:-2048≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,j⟩:=ugT (mix) D (by decide)
   linarith only[A,C,E,O,B,W,K,um,m,rb,f,P,D,F,S]
  ·have S:-2048≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YD,j,YH⟩|⟨YD,j,YH⟩|⟨YD,j⟩
   ·linarith only[A,C,E,Q,G,YJ,YI,K,V,m,uk,ez,YF,D,F,S]
   ·linarith only[A,C,E,Q,G,YJ,YI,V,m,uk,ez,YF,D,F,j,S]
   ·linarith only[A,C,E,Q,G,YJ,YI,K,V,m,uk,ez,YF,F,YD,S]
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
  have S:-2048≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨D,I⟩|⟨D,I⟩|⟨D,I,P⟩|⟨D,I,P⟩|⟨D,I⟩
  ·rcases ulh (ucN mix hp) D (by decide) with ⟨O,N⟩|⟨O,N,s⟩
   ·rcases hf with J|J
    ·linarith only[A,K,C,F,M,B,h.pay.floor,l,W,uk,U,V,ie,lf,I,S,J]
    ·linarith only[A,K,C,F,R,Q,M,E,B,f,W,x,d,U,V,D,I,S,J]
   ·rcases hf with J|J
    ·linarith only[A,K,C,F,R,Q,M,E,f,g,U,V,ie,I,O,S,J]
    ·linarith only[A,K,C,F,R,Q,M,E,B,f,W,x,d,U,V,D,I,S,J]
  ·obtain ⟨O,N,s⟩:=uet (ucN mix hp) D (by decide)
   rcases hf with J|J
   ·linarith only[A,K,C,F,R,Q,M,E,B,l,g,U,V,D,I,S,J]
   ·rcases h.far1 V more D with o|o
    ·rcases ubS h.q.hp (by decide) (281) with n|n
     ·rcases step53 i (0) with m|m
      ·linarith only[A,C,h.q.hv.1,h.q.ha,R,Q,V,D,J,n,m]
      ·linarith only[A,K,C,j,R,Q,M,E,f,W,x,d,U,V,D,I,S,J,m]
     ·linarith only[A,K,C,F,R,Q,M,E,B,l,g,W,U,D,I,S,J,n]
    ·linarith only[A,K,C,F,R,Q,M,E,B,f,W,x,d,U,D,I,S,J,o]
  ·rcases umh (ucN mix hp) D (by decide) with ⟨O,N,s⟩|⟨O,N⟩
   ·rcases hf with J|J
    ·linarith only[A,C,F,R,Q,M,E,f,g,U,V,ie,D,P,N,S,J]
    ·linarith only[A,C,F,R,Q,M,E,B,l,W,U,V,her,D,P,N,S,J]
   ·linarith only[A,K,C,F,j,M,B,h.pay.floor,f,W,U,hw,gr,her,P,O,S]
  ·obtain ⟨O,N⟩:=uqh (ucN mix hp) D (by decide)
   linarith only[A,K,C,F,j,M,B,h.pay.floor,f,W,U,hw,gr,her,D,P,S]
  ·obtain ⟨O,N⟩:=uqi (ucN mix hp) D (by decide)
   linarith only[A,K,C,F,j,M,B,h.pay.floor,f,W,U,hw,gr,her,D,I,S]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step j with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,S⟩
   ·rcases nu with K|K
    ·linarith only[A,J,C,F,U,P,O,N,B,E,l,yn,m,j,hs,hL,wx0,wx1,S,K]
    ·rcases ubS h.q.hp (by decide) (383) with Q|Q
     ·rcases step53 k (254) with V|V
      ·linarith only[A,U,h.q.hv.2,P,O,j,hk,wx0,K,V]
      ·linarith only[A,J,C,N,B,f,n,j,x,hk,hL,wx0,wx1,S,K,Q,V]
     ·linarith only[A,J,C,F,P,O,N,B,f,n,x,hs,hL,I,wx1,S,Q]
   ·rcases nu with K|K
    ·linarith only[A,J,C,F,U,P,O,N,B,E,l,yn,m,j,hs,wx0,wx1,wx3,S,K]
    ·linarith only[A,J,C,F,P,O,N,B,f,n,j,x,hs,wx0,wx1,wx3,S,K]
   ·rcases nu with K|K
    ·linarith only[A,J,C,F,U,P,O,N,B,E,l,yn,m,j,hs,wx0,wx1,wx3,S,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (255) with Q|Q
     ·linarith only[A,J,C,F,P,O,N,B,f,n,j,x,hs,wx0,wx1,wx3,S,K]
     ·linarith only[A,J,C,U,h.q.hv.2,P,O,N,h.pay.floor,h.limit,f,n,m,hs,I,wx1,wx3,S,Q]
   ·rcases nu with K|K
    ·linarith only[A,J,C,F,P,O,N,B,E,un,l,d,hs,rv,lmu,I,wx2,S,K]
    ·rcases uca nuq with Q|⟨Q,YH⟩
     ·linarith only[A,J,C,F,P,O,N,B,f,n,x,hs,I,wx0,wx2,S,K,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with V|V
      ·rcases h.vCases with W|⟨W,YC,YF,YE,YD,YB⟩
       ·rcases step53 k (0) with YA|YA
        ·linarith only[A,J,F,h.q.hK,P,O,N,B,un,f,d,hk,I,wx0,wx2,S,W]
        ·linarith only[A,J,C,F,N,B,E,d,hk,I,wx0,wx2,S,W,YA]
       ·linarith only[A,J,C,F,P,O,N,B,E,hs,rv,I,wx0,wx2,S,W,YB]
      ·rcases h.vCases with W|⟨W,YC,YF,YE,YD,YB⟩
       ·linarith only[A,J,C,F,P,O,N,B,h.limit,f,uk,m,hs,I,wx0,wx2,S,V,W]
       ·linarith only[A,m,V,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   have S:=rest3 (by omega)
   norm_num[urn,eSpec] at S
   rcases nu with s|s
   ·linarith only[A,C,F,U,P,O,N,B,E,l,d,yn,m,g,hs,lmu,I,y71,S,s]
   ·rcases uca nuq with K|⟨K,o⟩
    ·linarith only[A,C,F,P,O,N,B,f,n,g,x,hs,lmu,I,y71,S,s,K]
    ·rcases h.vCases with Q|⟨Q,YH,YK,YJ,YI,YG⟩
     ·rcases step53 k (0) with V|V
      ·linarith only[A,F,P,O,N,B,re,un,f,uk,g,hk,I,y71,S,K,o,Q]
      ·linarith only[A,C,F,N,B,E,d,g,hk,I,y71,S,K,o,Q,V]
     ·linarith only[A,C,F,P,O,N,B,E,g,hs,rv,I,y71,S,K,o,Q,YG]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,l⟩|⟨F,l⟩|⟨F,l⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,P,W,YF⟩|⟨D,P,W⟩|⟨D,P,W⟩|⟨D,P⟩|⟨D,P,W,YF⟩|⟨D,P,W⟩|⟨D,P,W,_⟩|⟨D,P⟩
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,YC,YJ,Yf⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,I,J,YM,o,YE,hg,hw,B,D]
   ·have f:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,YC,YJ⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,I,J,YM,o,YE,hg,hw,B,D]
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,YC,YJ⟩:=uqj (extra) D (by decide)
    linarith only[A,E,C,I,o,M,N,s,av,yn,ya,hg,hw,B,la,D,P,W,f]
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,YC⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (229) with V|V
    ·linarith only[A,C,I,J,YM,o,YE,hg,B,D,V]
    ·linarith only[A,E,O,C,U,o,M,N,K,s,av,yn,ya,hg,B,la,D,P,f]
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,YC,YJ,Yf⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (204) with V|V
    ·linarith only[A,E,C,I,o,M,N,s,av,yn,ya,hg,B,la,D,P,YF,f,V]
    ·rcases ubS h.q.hp (by decide) (205) with S|S
     ·linarith only[A,E,C,U,J,o,YE,M,N,K,av,B,F,D,P,YF,f,V]
     ·linarith only[A,E,U,o,YE,M,N,K,s,uv,ie,F,D,P,YF,f,S]
   ·have f:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,YC,YJ⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (178) with V|V
    ·linarith only[A,C,I,J,YM,o,YE,hg,B,D,V]
    ·rcases ubS h.q.hp (by decide) (179) with S|S
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·rcases h.vCases with YG|⟨YG,YU,Yo,YT,Yn,Ym⟩
       ·linarith only[A,E,O,U,o,YE,M,N,s,av,B,la,F,D,W,f,V,YG]
       ·linarith only[A,C,hg,B,D,S,YU,YT]
      ·linarith only[A,E,O,C,I,o,YE,M,N,s,av,ya,hg,B,D,W,f,S,R]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with R|R
      ·linarith only[A,E,O,U,o,YE,M,N,K,s,uv,ie,F,D,W,f,S]
      ·linarith only[A,E,O,C,U,o,YE,M,N,K,s,uv,ya,hg,B,D,W,f,R]
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,YC,YJ,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨V,m⟩|⟨V,m,YH,YB⟩|⟨V,m,YH,YB⟩|⟨V,m,YH,YB,YW⟩|⟨V,m,YH,YB,YW⟩
    ·linarith only[A,E,C,J,M,h.pay.floor,av,yn,ya,B,Q,lm,F,D,P,W,f,m]
    ·rcases ubS h.q.hp (by decide) (170) with S|S
     ·rcases step53 p (1653) with R|R
      ·linarith only[A,C,I,J,B,F,D,m,YB,S,R]
      ·linarith only[A,E,M,un,s,av,yn,ya,B,Q,F,D,P,W,f,YH,S,R]
     ·linarith only[A,E,U,M,s,ie,B,F,D,P,W,f,V,m,YH,YB,S]
    ·rcases h.ueM high with ⟨S,j⟩|S|⟨S,j,YA,d⟩|⟨S,j,YA,d⟩
     ·linarith only[A,V,S]
     ·rcases ubS h.q.hp (by decide) (170) with R|R
      ·linarith only[A,C,YM,hg,B,Q,lm,m,R]
      ·linarith only[A,U,B,Q,F,m,YH,S,R]
     ·linarith only[A,E,U,M,s,ie,B,F,D,P,W,f,V,m,j,YA,d]
     ·rcases ubS h.q.hp (by decide) (170) with R|R
      ·linarith only[A,C,J,hg,lm,m,j,R]
      ·rcases step53 p (1654) with YG|YG
       ·rcases h.vCases with YI|⟨YI,YN,YS,YR,YQ,YP⟩
        ·linarith only[A,E,C,M,s,high.w5,lm,F,D,P,W,f,V,d,R,YG,YI]
        ·linarith only[A,j,YN]
       ·rcases h.vCases with YI|⟨YI,YN,YS,YR,YQ,YP⟩
        ·linarith only[A,E,U,M,s,B,lm,F,D,P,W,f,V,d,R,YG,YI]
        ·linarith only[A,j,YN]
    ·linarith only[A,E,I,J,M,s,ie,B,lm,F,D,P,W,f,V,m,YB]
    ·linarith only[A,E,I,J,M,s,ie,B,lm,F,D,P,W,f,V,m,YB]
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YD,YC⟩:=ued (extra) D (by decide)
    rcases se F D with ⟨V,m⟩|V
    ·simp only at m
     rcases h.ubv high with ⟨S,j⟩|⟨S,j,YA,d⟩|⟨S,j,YA,d⟩|⟨S,j,YA,d,YO⟩|⟨S,j,YA,d,YO⟩
     ·linarith only[A,E,O,C,J,M,h.pay.floor,av,yn,ya,B,Q,lm,F,D,m,f,j]
     ·linarith only[A,E,O,C,I,M,s,yn,ya,B,Q,F,D,m,f,S,YA,d]
     ·rcases h.vCases with R|⟨R,n,g,x,YL,Ys⟩
      ·linarith only[A,E,O,C,M,s,yn,ya,B,lm,F,D,m,f,S,j,d,R]
      ·linarith only[A,C,U,Q,YA,R,n]
     ·linarith only[A,E,O,I,J,M,s,ie,B,lm,F,D,m,f,S,j,d]
     ·linarith only[A,E,O,I,J,M,s,ie,B,lm,F,D,m,f,S,j,d]
    ·rcases h.vCases with S|⟨S,j,YA,d,YO,YV⟩
     ·rcases h.ubv high with ⟨R,n⟩|⟨R,n,g,x⟩|⟨R,n,g,x⟩|⟨R,n,g,x,YL⟩|⟨R,n,g,x,YL⟩
      ·linarith only[A,E,O,C,I,J,M,h.pay.floor,av,B,Q,lm,F,P,V,f,n]
      ·linarith only[A,E,O,C,I,M,s,yn,ya,B,Q,F,P,V,f,R,g,x]
      ·linarith only[A,E,O,C,M,s,yn,ya,B,lm,F,P,V,f,S,R,n,x]
      ·linarith only[A,E,O,I,J,M,s,ie,B,lm,F,P,V,f,R,n,x]
      ·linarith only[A,E,O,I,J,M,s,ie,B,lm,F,P,V,f,R,n,x]
     ·rcases h.ubv high with ⟨R,n⟩|⟨R,n,g,x⟩|⟨R,n,g,x⟩|⟨R,n,g,x,YL⟩|⟨R,n,g,x,YL⟩
      ·linarith only[A,YO,R]
      ·linarith only[A,E,O,C,U,M,K,B,Q,F,P,V,f,S,j,YV,x]
      ·linarith only[A,C,U,Q,S,j,g]
      ·linarith only[A,ie,Q,S,j,n]
      ·linarith only[A,ie,Q,S,j,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   rcases hb2 F with YK|⟨YK,Yj⟩|YK
   ·linarith only[A,O,C,U,o,M,N,K,s,av,yn,ya,B,la,F,l,y,f,YK]
   ·linarith only[A,C,U,o,M,N,K,s,av,yn,ya,B,la,F,l,y,f,YK,Yj]
   ·linarith only[A,O,C,M,h.pay.floor,s,av,yn,ya,ie,B,Q,lm,F,l,y,f,YK]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,O,C,U,o,M,N,K,s,av,cm,B,Q,lm,la,F,y,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,O,C,U,o,M,N,K,s,av,B,Q,lm,la,F,l,y,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5063j (z:Site74) (J:ℚ) (b:J+2048≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5063 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,824415225,2676397482,-3500812568,-610483229,0,229590892,1232778744,71010162,1032957096,-1472972983,2427107,141298505,0,79994385⟩ (0) (46957403) ⟨by decide,by decide,by decide,jet75e355k56⟩
 dsimp only [F5063,holds,coords,R5063,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (187829612:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5236 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F5236 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj478k2:Rules53 .p 32 ⟨2484180,2484180,-1136420,205323,1129094,-1334277,-431085,28950,195023,1970673,62094,266309,-400170,1354225,0,0,66714⟩:=by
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
  rcases cost with ⟨D,E,f,U⟩|⟨D,E,f,U,YG⟩|⟨D,E⟩|⟨D,E,f⟩|⟨D,E⟩|⟨D,E,f⟩|⟨D,E,f⟩|⟨D,E⟩
  ·rcases h.ucJ with ⟨I,P⟩|⟨I,P⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩
   ·linarith only[B,K,A,G,C,uk,ue,l,o,O,D,U,I]
   ·rcases h.neg hz with M|⟨M,m⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·linarith only[B,K,A,h.q.hs,G,C,un,S,l,o,O,D,U]
     ·linarith only[B,K,A,G,C,N,S,ya,O,D,U,I,M,Q]
    ·linarith only[B,K,A,G,C,un,S,l,o,YA,D,U,M]
   ·linarith only[B,J,K,A,G,C,S,V,O,D,U,I,P,R]
   ·linarith only[B,J,K,A,G,C,S,V,O,D,U,I,P,R]
   ·linarith only[B,J,K,A,G,C,S,V,O,D,U,I,P,R]
   ·linarith only[B,A,G,C,S,V,O,az,D,U,I,P,R,W]
   ·linarith only[B,A,G,C,S,V,O,az,D,U,I,P,R,W]
  ·linarith only[B,K,A,h.q.hs,C,h.pay.pole.1,S,ue,l,O,D,U,YG]
  ·rcases h.noGPay with I|⟨I,P⟩|I
   ·rcases h.ucJ with ⟨M,m⟩|⟨M,m⟩|⟨M,m,YB,g⟩|⟨M,m,YB,g⟩|⟨M,m,YB,g⟩|⟨M,m,YB,g⟩|⟨M,m,YB,g⟩
    ·linarith only[B,F,A,s,G,C,av,l,o,O,D,E,I,m]
    ·linarith only[B,F,A,G,C,N,S,V,n,D,E,I,M,m]
    ·rcases h.ucM with Q|Q|Q|Q|⟨Q,d⟩|Q|Q|Q
     ·linarith only[M,Q]
     ·linarith only[m,Q]
     ·linarith only[B,F,A,YC,G,S,l,n,O,D,E,M,g,Q]
     ·linarith only[B,F,G,C,N,S,V,O,hz.hw,D,E,I,M,Q]
     ·linarith only[B,F,A,j,YC,G,N,S,V,O,D,E,M,d]
     ·linarith only[B,F,A,j,G,S,V,O,az,D,E,M,YB,Q]
     ·linarith only[B,F,A,j,YC,G,N,S,V,O,D,E,M,Q]
     ·linarith only[B,F,A,j,YC,G,N,S,V,O,D,E,M,Q]
    ·linarith only[B,G,N,re,un,S,V,n,o,O,D,E,I,g]
    ·linarith only[B,F,A,G,S,V,n,O,az,D,E,M,YB,g]
    ·linarith only[B,A,j,G,C,N,S,V,n,D,E,I,M,g]
    ·linarith only[B,A,j,YC,G,N,S,V,n,D,E,I,M,g]
   ·linarith only[B,F,A,s,G,C,h.pay.floor,av,l,o,O,D,E,P]
   ·rcases h.cash67 with M|⟨M,m⟩
    ·rcases h.ucJ with ⟨Q,d⟩|⟨Q,d⟩|⟨Q,d,YF,x⟩|⟨Q,d,YF,x⟩|⟨Q,d,YF,x⟩|⟨Q,d,YF,x⟩|⟨Q,d,YF,x⟩
     ·linarith only[M,Q]
     ·linarith only[B,J,A,G,N,un,S,V,n,o,D,E,I,d]
     ·linarith only[B,F,A,G,C,N,S,V,O,D,E,I,M,x]
     ·linarith only[B,K,G,N,un,S,ue,V,n,o,O,D,E,x]
     ·linarith only[B,F,A,G,S,V,n,O,az,D,E,M,YF,x]
     ·linarith only[B,A,G,N,re,S,V,n,O,D,E,I,M,x]
     ·linarith only[B,A,G,N,re,S,V,n,O,D,E,I,M,x]
    ·linarith only[B,F,K,A,s,G,ur,l,O,az,D,E,M,m]
  ·rcases h.noGPay with I|⟨I,P⟩|I
   ·linarith only[B,F,A,YC,s,C,h.pay.pole.1,l,o,O,D,E,f,I]
   ·linarith only[B,F,A,s,C,h.pay.floor,av,l,o,O,D,E,f,P]
   ·linarith only[B,F,A,j,s,S,av,l,O,az,D,E,f,I]
  ·rcases h.noGPay with I|⟨I,P⟩|I
   ·linarith only[B,F,A,G,C,um,S,V,n,O,az,D,E,I]
   ·linarith only[B,F,A,s,G,h.pay.floor,av,l,n,o,O,D,E,P]
   ·linarith only[B,F,A,s,G,S,av,l,n,O,az,D,E,I]
  ·linarith only[B,J,K,YE,YD,G,C,S,uk,l,n,YA,D,f]
  ·linarith only[B,J,K,YE,YD,C,S,uk,l,n,YA,D,E,f]
  ·rcases h.ucJ with ⟨I,P⟩|⟨I,P⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩
   ·linarith only[B,J,K,G,C,av,uk,V,n,YA,D,E,I,P]
   ·rcases ubS h.q.hp (by decide) (7) with M|M
    ·linarith only[A,n,YA,D,M]
    ·rcases ubV hb0 (by decide) (-3) with Q|Q
     ·linarith only[B,J,K,YE,YD,G,C,S,l,n,YA,E,I,Q]
     ·linarith only[B,J,K,YE,YD,G,C,S,V,n,E,I,P,M,Q]
   ·linarith only[B,J,K,YE,YD,G,C,S,V,n,D,E,I,P,R]
   ·linarith only[B,J,K,A,YE,YD,G,S,V,D,E,I,P,R,W]
   ·linarith only[B,J,K,YE,YD,G,C,S,V,n,D,E,I,P,R]
   ·linarith only[B,J,A,YE,YD,G,S,V,n,D,E,I,P,R,W]
   ·linarith only[B,J,A,YE,YD,G,S,V,n,D,E,I,P,R,W]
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
  rcases ucN cost hp with ⟨E,B⟩|⟨E,B,J⟩|⟨E,B,J⟩|⟨E,B⟩
  ·rcases hf with C|C
   ·linarith only[I,D,P,U,K,A,F,N,m,W,S,R,Q,B,C]
   ·linarith only[I,D,h.q.hv.1,h.q.ha,P,U,K,A,F,O,W,S,R,E,B,C]
  ·linarith only[I,D,P,U,K,A,N,f,O,V,S,R,Q,gr,B,J]
  ·rcases hf with C|C
   ·linarith only[I,D,P,U,K,A,j,N,O,V,S,R,Q,E,J,C]
   ·linarith only[I,D,P,K,A,F,N,O,W,S,R,ef,gr,E,J,C]
  ·rcases h.bucket R with C|⟨C,M⟩|⟨C,M⟩|⟨C,M⟩
   ·linarith only[h.q.hc,D,K,F,h.pay.floor,N,O,W,Q,hw,gr,her,E,B,C]
   ·linarith only[D,P,U,K,A,N,f,O,V,Q,hw,ef,gr,B,C,M]
   ·linarith only[D,P,U,K,A,N,f,O,V,S,Q,hw,ef,gr,B,C]
   ·linarith only[D,P,U,K,A,N,f,O,V,Q,hw,ef,gr,B,C,M]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=g;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step f with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,R⟩|⟨I,R,P,Q⟩|⟨I,R,P,Q⟩|⟨I,R,P⟩
   ·rcases nu with E|E
    ·linarith only[F,B,D,W,l,O,N,K,A,C,V,S,f,hs,I,R,E]
    ·linarith only[F,B,D,O,N,K,A,x,j,V,s,f,U,hs,I,R,E]
   ·rcases nu with E|E
    ·linarith only[F,B,D,W,l,O,N,K,A,C,V,S,f,hs,I,Q,E]
    ·linarith only[F,B,D,O,N,K,A,x,j,V,s,f,U,hs,I,Q,E]
   ·rcases nu with E|E
    ·linarith only[F,B,D,W,l,O,N,K,A,C,V,S,f,hs,I,Q,E]
    ·linarith only[F,B,D,O,N,K,A,x,j,V,s,f,U,hs,I,Q,E]
   ·rcases nu with E|E
    ·linarith only[F,B,D,g,O,N,K,A,C,o,S,U,hs,J,P]
    ·rcases step53 k (1) with n|n
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
      ·linarith only[F,B,D,g,O,N,K,A,j,o,S,U,hk,J,P]
      ·linarith only[F,B,D,O,N,K,A,h.limit,j,uk,ya,U,hs,J,P,m]
     ·linarith only[F,B,D,K,A,C,o,S,U,hk,rv,J,P,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[B,D,W,l,h.q.hs,O,N,K,A,C,V,S,d,hs,J,y,I]
   ·rcases uca nuq with E|⟨E,YA⟩
    ·linarith only[B,D,O,N,K,A,j,uv,V,s,d,U,hs,J,y,I,E]
    ·linarith only[B,D,g,O,N,K,A,C,o,S,d,hs,rv,J,y,I]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,W⟩|⟨J,W⟩|⟨J,W⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,Q,R,YD⟩|⟨I,Q,R⟩|⟨I,Q,R⟩|⟨I,Q⟩|⟨I,Q,R,YD⟩|⟨I,Q,R⟩|⟨I,Q,R,_⟩|⟨I,Q⟩
   ·linarith only[B,h.q.hv.2,YE,P,V,hg,hw,A,I]
   ·linarith only[B,h.q.hv.2,YE,P,V,hg,hw,A,I]
   ·linarith only[F,B,P,V,K,D,m,av,x,hg,n,hw,A,la,I,R]
   ·linarith only[F,C,E,B,P,K,D,g,m,av,x,hg,A,la,I,Q]
   ·rcases ubS h.q.hp (by decide) (12) with O|O
    ·linarith only[F,B,P,K,D,g,un,av,x,hg,n,A,la,I,YD,O]
    ·rcases step53 e (0) with N|N
     ·rcases step53 k (19) with s|s
      ·linarith only[B,P,V,n,I,O,N,s]
      ·linarith only[F,E,B,K,D,m,av,x,n,A,J,I,YD,O,s]
     ·linarith only[F,E,P,V,K,D,g,m,uv,x,J,I,YD,O,N]
   ·rcases ubS h.q.hp (by decide) (10) with O|O
    ·linarith only[h.q.he.2,B,h.q.hv.2,YE,P,V,hg,A,I,O]
    ·rcases ubS h.q.hp (by decide) (11) with N|N
     ·rcases step53 e (0) with s|s
      ·linarith only[B,YE,P,V,hg,n,A,I,N,s]
      ·rcases h.cash67 with YG|⟨YG,YK⟩
       ·linarith only[F,E,P,V,K,D,m,x,hg,A,la,I,R,O,s,YG]
       ·linarith only[F,E,B,P,V,K,D,av,x,hg,A,I,R,O,s,YG]
     ·rcases ubS h.q.hp (by decide) (12) with s|s
      ·linarith only[F,C,E,P,V,K,D,m,av,ay,n,A,J,I,R,N]
      ·linarith only[F,C,E,P,V,K,D,m,uv,ay,n,A,J,I,R,s]
   ·rcases h.ubv high with ⟨O,o⟩|⟨O,o,YF,YA⟩|⟨O,o,YF,YA⟩|⟨O,o,YF,YA,YJ⟩|⟨O,o,YF,YA,YJ⟩
    ·linarith only[F,C,B,K,h.pay.floor,av,x,n,A,M,d,J,I,R,o]
    ·rcases h.ueM high with ⟨N,S⟩|N|⟨N,S,l,U⟩|⟨N,S,l,U⟩
     ·linarith only[O,N]
     ·linarith only[F,C,E,B,K,m,x,A,M,J,I,R,O,o,YA]
     ·linarith only[F,E,K,m,ay,n,A,J,I,R,O,o,YF,S,U]
     ·linarith only[F,E,K,m,ay,n,A,J,I,R,O,o,YF,S,U]
    ·linarith only[F,E,K,un,m,uv,ay,n,A,M,high.w5,J,I,R,YA]
    ·linarith only[F,C,B,K,m,ay,n,A,d,J,I,R,O,o,YA]
    ·linarith only[F,C,B,K,m,ay,n,A,d,J,I,R,O,o,YA]
   ·rcases se J I with ⟨O,o⟩|O
    ·simp only at o
     rcases h.ubv high with ⟨N,S⟩|⟨N,S,l,U⟩|⟨N,S,l,U⟩|⟨N,S,l,U,YH⟩|⟨N,S,l,U,YH⟩
     ·linarith only[F,C,B,K,h.pay.floor,av,x,n,A,M,d,J,I,Q,S]
     ·linarith only[F,C,E,B,K,m,x,A,M,J,I,Q,N,S,U]
     ·linarith only[F,E,K,un,m,uv,ay,n,A,M,high.w5,J,I,Q,U]
     ·linarith only[F,C,B,K,m,ay,n,A,d,J,I,Q,N,S,U]
     ·linarith only[F,C,B,K,m,ay,n,A,d,J,I,Q,N,S,U]
    ·rcases h.ubv high with ⟨N,S⟩|⟨N,S,l,U⟩|⟨N,S,l,U⟩|⟨N,S,l,U,YH⟩|⟨N,S,l,U,YH⟩
     ·linarith only[F,C,B,K,h.pay.floor,av,x,n,A,M,d,J,Q,O,S]
     ·linarith only[F,C,E,B,K,m,x,A,M,J,Q,O,N,S,U]
     ·linarith only[F,E,K,un,m,uv,ay,n,A,M,high.w5,J,Q,O,U]
     ·linarith only[F,C,B,K,m,ay,n,A,d,J,Q,O,N,S,U]
     ·linarith only[F,C,B,K,m,ay,n,A,d,J,Q,O,N,S,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨f,j⟩|⟨f,j,YC,YB⟩|⟨f,j,YC,YB⟩|⟨f,j,YC,YB,YI⟩|⟨f,j,YC,YB,YI⟩
   ·linarith only[C,E,P,V,K,D,av,x,A,M,d,la,J,W,y,f]
   ·linarith only[C,E,B,YE,P,K,D,m,x,M,d,la,J,W,y,f]
   ·linarith only[E,P,K,D,un,m,av,x,A,M,d,la,J,W,y,j]
   ·linarith only[C,E,P,V,K,D,m,ay,n,A,d,J,W,y,f,j]
   ·linarith only[C,E,P,V,K,D,m,ay,n,A,d,J,W,y,f,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[C,E,P,K,D,g,m,av,x,cm,A,M,d,la,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨f,j⟩|⟨f,j,YC,YB⟩|⟨f,j,YC,YB⟩|⟨f,j,YC,YB,YI⟩|⟨f,j,YC,YB,YI⟩
   ·linarith only[C,E,B,P,V,K,D,av,x,cm,A,M,d,W,y,f]
   ·linarith only[C,E,B,YE,P,V,K,D,m,x,cm,M,d,W,y,f]
   ·linarith only[E,P,K,D,un,m,av,x,cm,A,M,d,la,W,y,j]
   ·linarith only[C,E,P,V,K,D,m,ay,cm,n,A,d,W,y,f,j]
   ·linarith only[C,E,P,V,K,D,m,ay,cm,n,A,d,W,y,f,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5145 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F5145 z:=by
 have h:=pay ⟨2484180,2484180,-1136420,205323,1129094,-1334277,-431085,28950,195023,1970673,62094,266309,-400170,1354225,0,0,66714⟩ ⟨by decide,by decide,by decide,cast75xj478k2⟩
 dsimp only [F5145,holds,coords,R5145,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5004 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F5004 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5016 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F5016 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5152 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F5152 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xx307k0:Rules53 .g 32 ⟨65146,65146,20,45,70,25,-2,0,10,-24144008,0,0,754621,0,0,0,0⟩:=by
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
  rcases cost with ⟨A,D,M,K⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩
  ·linarith only[F,C,E,B,h.q.hK,I,A]
  ·linarith only[F,C,E,B,I,G,A]
  ·linarith only[F,C,E,B,I,G,A]
  ·linarith only[F,C,E,B,h.q.hr,N,G,A]
  ·linarith only[F,C,E,B,O,P,J,A]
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
  rcases cost with ⟨A,D⟩|⟨A,D⟩|⟨A,D,K⟩|⟨A,D,K⟩|⟨A,D⟩
  ·linarith only[F,C,E,B,h.b0,h.so,J,M,I,her]
  ·linarith only[F,C,E,B,h.b0,h.so,J,I,her,A]
  ·linarith only[F,C,E,B,h.b0,J,I,ef,her,A]
  ·linarith only[F,C,E,B,J,I,hw,her,A]
  ·linarith only[F,C,E,B,J,I,hw,her,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step K with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[B,D,A,I,J,Q,hk,hs,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket O with F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[J,D,A,N,f,P,O,hw,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,P,Q,R,O,B,S,C]
   ·rcases se F C with ⟨U,W⟩|U
    ·simp only at W
     linarith only[J,D,E,A,P,Q,R,O,B,S,C]
    ·linarith only[J,D,E,A,P,Q,R,O,B,S,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,j,B,S,la,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5006 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F5006 z:=by
 have h:=pay ⟨65146,65146,20,45,70,25,-2,0,10,-24144008,0,0,754621,0,0,0,0⟩ ⟨by decide,by decide,by decide,cast75xx307k0⟩
 dsimp only [F5006,holds,coords,R5006,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76tb1132k5:uAos .skip 32 ⟨123466465,100855794,-197194099,45221385,54120302,-97852522,-28654159,-372254,30547724,115579012,0,13105296,-29156200,6402744,4890961,0,0⟩ 0 3201370:=by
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
  rcases cost with ⟨A,G,s,o⟩|⟨A,G⟩|⟨A,G⟩|⟨A,G⟩|⟨A,G⟩
  ·have O:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.vCases with E|⟨E,W,YD,YC,YB,YA⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·linarith only[C,F,h.q.hs,Q,D,B,S,g,K,A,G,O,E,M]
    ·rcases ubS h.q.hp (by decide) (0) with V|V
     ·linarith only[C,F,Q,D,B,I,l,R,J,K,A,G,O,E,M]
     ·linarith only[C,h.q.he.2,F,h.b0,h.so,D,I,d,m,R,A,G,O,E,V]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·linarith only[C,F,Q,D,B,S,f,J,n,A,G,O,E,M]
    ·linarith only[R,W,M]
  ·have O:-64≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with E|⟨E,W⟩|E
   ·linarith only[C,P,N,U,h.q.ha,Q,D,B,S,R,J,K,A,O,E]
   ·linarith only[C,P,N,F,U,Q,D,I,S,R,J,K,A,O,E]
   ·linarith only[C,P,N,F,U,Q,D,B,I,S,R,J,K,A,O]
  ·have O:-64≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,P,N,F,U,Q,D,B,I,S,R,J,K,A,O]
  ·have O:-64≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,P,N,F,U,Q,D,B,I,S,R,J,K,A,O]
  ·have O:-64≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases ubS h.q.hp (by decide) (3) with E|E
   ·linarith only[h.q.hv.1,f,j,A,E]
   ·linarith only[C,P,F,Q,h.so,D,I,m,x,R,f,n,A,O,E]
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
  have K:-64≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩|⟨A,C,R⟩|⟨A,C⟩
  ·rcases hf with J|J
   ·linarith only[E,D,B,h.b0,h.so,S,F,Q,P,M,O,I,N,A,K,J]
   ·linarith only[E,D,B,h.b0,h.so,S,h.pay.pole.1,U,V,M,O,I,N,A,K,J]
  ·linarith only[E,D,B,h.b0,h.so,S,F,Q,P,M,O,I,N,her,A,K]
  ·linarith only[E,D,B,h.b0,h.so,S,F,Q,P,M,O,I,N,ef,her,K]
  ·linarith only[E,D,B,h.bi,S,F,Q,P,M,O,I,N,hw,her,A,K]
  ·linarith only[E,D,B,h.bi,S,F,Q,P,M,O,I,N,hw,her,A,K]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step V with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 F
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨C,N⟩,K⟩|⟨⟨C,N,m,s⟩,K⟩|⟨⟨C,N,m,s⟩,K⟩|⟨⟨C,N,m⟩,K⟩
   ·rcases nu with E|E
    ·linarith only[I,B,J,Q,O,P,A,j,o,U,V,S,hk,hL,C,K,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (48) with W|W
     ·linarith only[I,B,Q,O,P,A,j,f,V,S,hs,hL,C,K,E,W]
     ·linarith only[I,h.q.he.2,B,Q,O,P,A,R,f,U,S,hk,hL,F,K,W]
   ·rcases nu with E|E
    ·linarith only[I,B,J,Q,O,P,A,j,o,U,V,S,hk,C,N,K,E]
    ·linarith only[I,B,J,Q,O,P,R,n,f,U,V,S,hk,C,N,K,E]
   ·rcases nu with E|E
    ·linarith only[I,B,J,Q,O,P,A,j,o,U,V,S,hk,C,N,K,E]
    ·linarith only[I,B,J,Q,O,P,R,n,f,U,V,S,hk,C,N,K,E]
   ·linarith only[I,B,Q,O,P,A,R,n,d,U,S,hk,rv,F,C,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have K:=rest3 (by omega)
   norm_num[urn,urj] at K
   rcases nu with C|C
   ·linarith only[h.q.he.2,B,Q,O,P,A,j,o,U,x,S,hk,rv,lmu,F,K,C]
   ·linarith only[B,J,Q,O,P,R,n,f,U,x,S,hk,rv,lmu,F,K,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   rcases one with ⟨B,J,j,YE⟩|⟨B,J,j⟩|⟨B,J,j⟩|⟨B,J⟩|⟨B,J,j,YE⟩|⟨B,J,j⟩|⟨B,J,j,_⟩|⟨B,J⟩
   ·have O:-64≤yJ:=by clear * - jm B;omega
    linarith only[o,I,h.q.ha,S,R,hg,hw,A,B]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    linarith only[o,I,h.q.ha,S,R,hg,hw,A,B]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    linarith only[F,o,S,R,K,C,un,d,U,hg,m,hw,A,B,J,O]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    linarith only[F,M,E,I,S,R,K,C,un,d,U,hg,m,A,B,O]
   ·have O:-32≤yJ:=by clear * - jm B;omega
    linarith only[F,E,I,S,R,K,C,un,d,U,hg,m,A,B,J,O]
   ·have O:32≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (11) with P|P
    ·rcases step53 i (0) with N|N
     ·linarith only[F,M,o,S,K,un,x,d,U,hg,A,la,B,O,P,N]
     ·rcases ubS h.q.hp (by decide) (10) with n|n
      ·linarith only[h.q.he.2,o,I,h.q.ha,S,R,hg,A,B,n]
      ·linarith only[F,M,I,S,R,K,x,d,U,m,A,D,B,O,N,n]
    ·rcases h.vCases with N|⟨N,V,YA,l,YD,YF⟩
     ·linarith only[F,M,s,E,S,R,K,x,d,U,A,D,B,O,P,N]
     ·linarith only[F,M,E,I,f,K,C,U,m,A,D,B,O,P,V,YF]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    rcases h.vCases with P|⟨P,YB,YK,YJ,YI,YG⟩
    ·rcases h.ubv high with ⟨N,V⟩|⟨N,V,YA,l⟩|⟨N,V,YA,l⟩|⟨N,V,YA,l,YD⟩|⟨N,V,YA,l,YD⟩
     ·linarith only[F,s,E,f,K,d,U,A,Q,lm,D,B,J,O,P,N]
     ·linarith only[F,s,E,f,K,x,U,A,Q,D,B,J,O,P,N,V]
     ·linarith only[F,E,h.q.ha,f,K,x,U,A,lm,D,B,J,O,P,N,V]
     ·linarith only[F,s,f,K,x,U,m,A,lm,D,B,J,O,P,N,V]
     ·rcases ubS h.q.hp (by decide) (11) with n|n
      ·linarith only[F,f,K,x,U,m,A,lm,D,B,J,O,P,N,V,n]
      ·linarith only[F,s,E,f,K,x,U,A,YC,D,B,J,O,P,N,n]
    ·linarith only[F,E,f,K,C,U,m,A,Q,D,B,J,O,P,YB,YG]
   ·have O:-64≤yJ:=by clear * - jm B;omega
    rcases se D B with ⟨P,YB⟩|P
    ·simp only at YB
     linarith only[F,M,E,I,f,K,x,uv,U,m,A,Q,YC,D,B,O]
    ·linarith only[F,M,E,I,f,K,x,uv,U,m,A,Q,YC,D,P,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   rcases hb2 D with g|⟨g,YH⟩|g
   ·linarith only[M,E,I,S,R,K,C,un,d,U,m,A,D,W,O,g]
   ·linarith only[E,I,S,R,K,C,un,d,U,m,A,D,W,O,g,YH]
   ·linarith only[M,E,f,R,K,x,uv,U,m,A,Q,YC,D,W,O,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   linarith only[M,E,S,R,K,C,un,d,U,cm,m,A,Q,lm,D,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=jr (by omega)
   norm_num[urn,urj] at O
   linarith only[M,E,S,R,K,C,un,d,U,cm,m,A,Q,lm,W,O]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6002 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 32 d C E → 0≤T0 32 z d+C*z.mix+E*J):F6002 z:=by
 have h:=pay ⟨123466465,100855794,-197194099,45221385,54120302,-97852522,-28654159,-372254,30547724,115579012,0,13105296,-29156200,6402744,4890961,0,0⟩ (0) (3201370) ⟨by decide,by decide,by decide,jet76tb1132k5⟩
 dsimp only [F6002,holds,coords,R6002,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3201370:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1133k5:JRulesB72 .z .skip 32 ⟨201711089,100855794,-197194099,44644284,54697403,-97852522,-8768961,-372254,32564126,146808376,0,21465240,-50195817,0,6953599,636422,730746⟩ 0 0:=by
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
  rcases cost with ⟨D,C,J,I⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩
  ·rcases h.vCases with N|⟨N,V,YC,YB,YA,l⟩
   ·rcases ubS h.q.hp (by decide) (0) with R|R
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·linarith only[A,F,E,O,h.so,B,m,K,M,D,C,J,I,N,Q]
     ·linarith only[A,F,E,O,B,G,m,P,K,M,D,C,J,I,N,Q]
    ·linarith only[A,F,h.q.he.2,E,O,h.so,G,d,j,P,D,C,J,I,N,R]
   ·linarith only[A,F,E,O,B,S,P,o,K,n,D,C,J,I,N,V]
  ·linarith only[A,F,f,W,s,E,O,B,G,S,P,K,M,hz.hw,D,C]
  ·linarith only[A,F,f,W,s,E,O,B,G,S,P,K,M,hz.hw,D,C]
  ·linarith only[A,F,f,W,s,E,O,B,G,S,P,K,M,hz.hw,D,C]
  ·linarith only[A,F,f,W,E,O,G,j,x,g,P,o,n,U,D,C]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩
  ·rcases hf with I|I
   ·linarith only[A,F,E,h.q.he.2,D,h.q.hK,Q,h.so,J,S,R,N,P,U,O,C,I]
   ·linarith only[A,F,E,h.q.he.1,D,Q,h.so,M,V,W,N,P,U,O,B,C,I]
  ·rcases hf with I|I
   ·linarith only[A,F,E,D,f,Q,h.so,J,S,R,N,P,U,O,B,C,I]
   ·linarith only[A,F,E,h.q.he.1,D,Q,h.so,M,V,W,N,P,U,O,B,C,I]
  ·linarith only[A,F,E,D,Q,h.so,M,J,S,R,N,P,O,gr,her,B,K]
  ·linarith only[A,F,E,D,f,Q,J,S,R,N,P,O,hw,gr,her,B,K]
  ·linarith only[A,F,E,D,f,Q,J,S,R,N,P,O,hw,gr,her,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,I⟩|⟨B,I,N,Q⟩|⟨B,I,N,Q⟩|⟨B,I,N⟩
   ·have lh:=(logs rfl E).1 hL
    rcases nu with D|D
    ·linarith only[A,K,F,C,P,O,J,f,j,S,V,U,hk,hX,B,I,lh,D]
    ·linarith only[A,K,C,s,P,O,R,W,m,S,V,U,hk,hX,B,I,lh,D]
   ·rcases nu with D|D
    ·linarith only[A,K,F,C,P,O,J,f,j,S,V,U,hk,B,I,N,Q,D]
    ·linarith only[A,K,C,s,P,O,R,W,m,S,V,U,hk,B,I,N,Q,D]
   ·rcases nu with D|D
    ·linarith only[A,K,F,C,P,O,J,f,j,S,V,U,hk,B,I,N,Q,D]
    ·linarith only[A,K,C,s,P,O,R,W,m,S,V,U,hk,B,I,N,Q,D]
   ·have lz:=(logs rfl E).2 B
    linarith only[A,K,F,C,P,O,R,W,n,S,U,hk,rv,E,I,N,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[A,F,C,P,O,J,f,j,S,o,U,hs,hX,lmu,xmu,E,y,B]
   ·linarith only[A,F,C,P,O,R,W,n,S,o,U,hk,rv,lmu,xmu,E,y,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,YA⟩|⟨E,YA⟩|⟨E,YA⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,Q,P,YE⟩|⟨D,Q,P⟩|⟨D,Q,P⟩|⟨D,Q⟩|⟨D,Q,P,YE⟩|⟨D,Q,P⟩|⟨D,Q,P,_⟩|⟨D,Q⟩
   ·have lz:=(logs rfl E).1 Q
    linarith only[A,W,YC,YB,h.b0,n,hg,hw,B,D]
   ·linarith only[A,W,YC,YB,h.b0,n,hg,hw,B,D]
   ·have lz:=(logs rfl E).1 Q
    linarith only[A,F,I,W,n,J,un,g,f,hg,o,hw,B,la,D,P,lz]
   ·rcases ubS h.q.hp (by decide) (14) with S|S
    ·linarith only[A,F,K,I,C,W,h.b0,J,un,g,f,hg,B,la,D,Q,S]
    ·linarith only[A,F,K,I,C,YC,O,n,s,uv,f,o,B,E,D,Q,S]
   ·have lz:=(logs rfl E).1 Q
    linarith only[A,F,M,C,O,n,J,un,g,f,hg,o,B,D,P,YE,lz]
   ·rcases h.vCases with S|⟨S,j,YK,YH,YJ,YG⟩
    ·rcases ubS h.q.hp (by decide) (11) with N|N
     ·rcases ubS h.q.hp (by decide) (10) with U|U
      ·linarith only[A,YD,W,YC,YB,h.b0,n,hg,B,D,U]
      ·linarith only[A,F,K,C,W,h.b0,un,s,g,f,hg,B,la,D,Q,P,N]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
      ·linarith only[A,F,K,M,C,O,s,g,ay,B,E,D,Q,P,S,N,U]
      ·linarith only[A,F,K,M,C,O,n,s,g,f,B,E,D,Q,P,S,N]
    ·rcases ubS h.q.hp (by decide) (11) with N|N
     ·linarith only[A,YD,hg,B,D,j,YH,N]
     ·linarith only[A,F,K,C,O,J,f,o,B,E,D,Q,P,S,j,YG,N]
   ·have lz:=(logs rfl E).1 Q
    rcases h.vCases with S|⟨S,j,YK,YH,YJ,YG⟩
    ·rcases h.ubv high with ⟨N,V⟩|⟨N,V,m,l⟩|⟨N,V,m,l⟩|⟨N,V,m,l,YF⟩|⟨N,V,m,l,YF⟩
     ·linarith only[A,F,I,M,C,O,g,f,B,R,d,E,D,P,lz,S,N]
     ·rcases ubS h.q.hp (by decide) (10) with U|U
      ·linarith only[A,F,I,YD,W,YB,O,s,f,hg,R,d,D,P,lz,N,U]
      ·linarith only[A,F,I,M,C,O,s,f,B,E,D,P,lz,S,N,V,U]
     ·linarith only[A,F,I,C,YB,O,s,f,B,d,E,D,P,lz,S,N,V]
     ·linarith only[A,F,I,M,O,s,f,o,B,d,E,D,P,lz,S,N,V]
     ·linarith only[A,F,I,M,O,s,f,o,B,d,E,D,P,lz,S,N,V]
    ·linarith only[A,F,I,C,O,J,f,o,B,R,E,D,P,lz,S,j,YG]
   ·rcases se E D with ⟨S,j⟩|S
    ·simp only at j
     rcases h.ubv high with ⟨N,V⟩|⟨N,V,m,l⟩|⟨N,V,m,l⟩|⟨N,V,m,l,YF⟩|⟨N,V,m,l,YF⟩
     ·linarith only[A,F,K,I,C,O,uv,g,f,o,B,R,d,E,D,j,N]
     ·linarith only[A,F,K,I,M,C,O,s,f,o,B,R,E,D,j,N,V]
     ·rcases h.vCases with U|⟨U,YI,YQ,YP,YO,YN⟩
      ·linarith only[A,F,K,I,C,YB,O,s,f,B,d,E,D,j,N,V,U]
      ·linarith only[A,YD,C,R,m,U,YI]
     ·rcases ubS h.q.hp (by decide) (11) with U|U
      ·linarith only[A,F,K,I,O,s,f,o,B,d,E,D,j,N,V,m,U]
      ·linarith only[A,F,K,I,C,O,s,f,o,B,high.w5,E,D,j,N,m,U]
     ·linarith only[A,F,K,I,C,O,s,f,o,B,d,E,D,j,N,V,m]
    ·linarith only[A,F,K,I,M,C,O,s,g,f,o,B,R,d,E,Q,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,K,I,C,O,n,J,un,g,f,o,B,R,d,E,YA,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with x|⟨x,YM,YL⟩|x
   ·linarith only[A,K,I,M,C,O,n,J,un,g,f,cm,o,B,E,y,x]
   ·linarith only[A,C,O,n,J,un,g,f,cm,o,R,d,E,y,x,YM,YL]
   ·linarith only[A,K,I,M,C,O,s,g,f,cm,o,B,R,d,E,y,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with x|x
   ·linarith only[A,K,I,C,O,n,J,un,g,f,o,B,R,d,E,YA,y]
   ·linarith only[A,K,I,M,C,O,n,J,s,g,f,cm,o,R,d,y,x]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6005 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6005 z:=by
 have h:=pay ⟨201711089,100855794,-197194099,44644284,54697403,-97852522,-8768961,-372254,32564126,146808376,0,21465240,-50195817,0,6953599,636422,730746⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1133k5⟩
 dsimp only [F6005,holds,coords,R6005,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z190k19:JRulesB72 .z .skip 1024 ⟨4000000500,4000000500,-3999999980,731563495,2546254167,-3277817522,218838687,0,2180425726,4000000010,54709673,404789421,-2180425596,4000000002,363404287,0,0⟩ 0 0:=by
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
  rcases cost with ⟨B,K,YB,YA⟩|⟨B,K⟩|⟨B,K⟩|⟨B,K⟩|⟨B,K⟩
  ·rcases h.vCases with D|⟨D,G,N,P,YD,YC⟩
   ·rcases ubS h.q.hp (by decide) (0) with o|o
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with n|n
     ·linarith only[A,C,E,h.q.hK,I,J,O,l,Q,S,B,K,D]
     ·linarith only[A,C,E,I,J,O,h.limit,l,ya,Q,S,B,K,D,n]
    ·linarith only[A,C,M,E,I,J,um,V,g,B,K,D,o]
   ·linarith only[A,C,E,I,J,O,s,U,Q,x,B,K,D]
  ·rcases h.noGPay with D|⟨D,G⟩|D
   ·linarith only[A,h.q.he.1,R,h.q.hv.2,f,W,az,hz.hw,B,D]
   ·linarith only[A,C,F,R,h.q.hr,I,h.pay.floor,s,j,d,Q,S,B,G]
   ·linarith only[A,C,F,R,I,O,s,j,d,ue,Q,S,B,D]
  ·linarith only[A,C,F,h.q.he.1,R,h.q.hr,I,h.pay.floor,j,rb,U,Q,S,B]
  ·linarith only[A,C,F,h.q.he.1,R,h.q.hr,I,h.pay.floor,j,rb,U,Q,S,B]
  ·rcases h.ucJ with ⟨D,G⟩|⟨D,G⟩|⟨D,G,N,P⟩|⟨D,G,N,P⟩|⟨D,G,N,P⟩|⟨D,G,N,P⟩|⟨D,G,N,P⟩
   ·linarith only[A,C,F,E,I,J,uv,j,g,U,x,m,B,G]
   ·linarith only[A,C,F,E,f,W,I,J,V,U,x,m,B,D]
   ·linarith only[A,C,F,M,E,f,W,I,h.pay.floor,V,U,B,D,G,N]
   ·linarith only[A,C,F,M,E,f,W,I,V,U,B,D,G,N,P]
   ·linarith only[A,C,F,M,E,f,W,I,h.pay.floor,V,U,B,D,G,N]
   ·linarith only[A,C,F,M,E,f,W,I,V,U,B,D,G,N,P]
   ·linarith only[A,C,F,M,E,f,W,I,V,U,B,D,G,N,P]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩
  ·linarith only[A,E,D,h.cz,P,h.pay.floor,J,I,O,Q,M,F,K,gr,her]
  ·linarith only[A,E,D,h.b0,h.so,h.cz,P,J,I,M,F,K,gr,her,B]
  ·linarith only[A,E,D,h.b0,h.cz,P,J,I,M,F,K,ef,gr,her,B]
  ·linarith only[A,E,D,h.cz,h.pay.floor,J,I,O,M,F,K,hw,gr,her,B]
  ·linarith only[A,E,D,h.cz,h.pay.floor,J,I,O,M,F,K,hw,gr,her,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,K⟩|⟨D,K,V,o⟩|⟨D,K,V,o⟩|⟨D,K,V⟩
   ·have lh:=(logs rfl I).1 hL
    rcases nu with F|F
    ·linarith only[A,J,Q,E,P,O,N,C,B,f,j,m,n,R,hk,D,lh,F]
    ·linarith only[A,J,E,P,O,N,C,B,S,W,R,U,hk,D,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,J,Q,E,P,O,N,C,B,f,j,m,n,R,hk,D,K,F]
    ·linarith only[A,J,E,P,O,N,C,B,S,W,R,U,hk,D,K,F]
   ·rcases nu with F|F
    ·linarith only[A,J,Q,E,P,O,N,C,B,f,j,m,n,R,hk,D,K,F]
    ·linarith only[A,J,E,P,O,N,C,B,S,W,R,U,hk,D,K,F]
   ·have lz:=(logs rfl I).2 D
    linarith only[A,J,Q,E,P,O,N,C,B,S,s,hk,rv,I,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[A,E,h.q.hr,h.q.hK,N,C,B,f,j,x,U,hs,rv,lmu,I,D]
   ·linarith only[A,E,P,O,N,C,S,W,s,x,U,hk,rv,lmu,I,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,d⟩|⟨I,d⟩|⟨I,d⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,S,m,YF⟩|⟨D,S,m⟩|⟨D,S,m⟩|⟨D,S⟩|⟨D,S,m,YF⟩|⟨D,S,m⟩|⟨D,S,m,_⟩|⟨D,S⟩
   ·have lz:=(logs rfl I).1 S
    linarith only[A,C,h.q.hv.2,h.q.ha,U,x,hg,hw,B,D]
   ·linarith only[A,C,h.q.hv.2,h.q.ha,U,x,hg,hw,B,D]
   ·have lz:=(logs rfl I).1 S
    linarith only[A,F,C,U,x,N,J,K,n,hg,g,hw,B,la,D,lz]
   ·linarith only[A,F,O,E,M,U,N,J,K,un,n,yn,ya,hg,B,la,D]
   ·have lz:=(logs rfl I).1 S
    rcases ubS h.q.hp (by decide) (409) with Q|Q
    ·linarith only[A,F,C,U,x,N,J,K,n,yn,ya,hg,B,la,D,lz,Q]
    ·rcases h.ueM high with ⟨P,YA⟩|P|⟨P,YA,YC,YE⟩|⟨P,YA,YC,YE⟩
     ·linarith only[A,F,E,M,U,x,N,J,n,g,B,I,D,lz,Q,P]
     ·linarith only[A,F,E,M,N,J,f,n,g,B,I,D,lz,Q,P]
     ·linarith only[A,F,M,U,x,N,J,f,uv,hg,g,B,D,lz,P,YA]
     ·linarith only[A,F,h.q.he.2,M,C,U,x,N,h.pay.floor,f,hg,B,D,lz,P,YC]
   ·rcases ubS h.q.hp (by decide) (358) with Q|Q
    ·rcases step53 i (0) with P|P
     ·linarith only[A,F,O,C,U,N,J,K,n,yn,ya,hg,B,la,D,Q,P]
     ·rcases ubS h.q.hp (by decide) (357) with V|V
      ·linarith only[A,h.q.he.2,C,h.q.hv.2,h.q.ha,U,x,hg,B,D,V]
      ·linarith only[A,F,O,C,U,x,N,J,f,n,g,B,I,D,P,V]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[A,F,O,E,M,N,J,f,n,ay,g,B,I,D,Q,P]
     ·linarith only[A,F,O,E,M,U,x,N,J,f,n,ya,hg,g,B,D,P]
   ·have lz:=(logs rfl I).1 S
    rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,YD,s⟩|⟨Q,W,YD,s⟩|⟨Q,W,YD,s,YI⟩|⟨Q,W,YD,s,YI⟩
    ·linarith only[A,F,E,M,N,h.pay.floor,n,g,B,R,l,I,D,lz,W]
    ·linarith only[A,F,E,M,C,N,f,yn,ya,R,l,I,D,lz,Q,s]
    ·linarith only[A,F,M,N,f,n,B,R,l,I,D,lz,Q,W,s]
    ·linarith only[A,F,E,C,N,f,g,B,l,I,D,lz,Q,W,s]
    ·linarith only[A,F,E,C,N,f,g,B,l,I,D,lz,Q,W,s]
   ·rcases se I D with ⟨Q,W⟩|Q
    ·simp only at W
     rcases h.vCases with P|⟨P,YA,YC,YE,YJ,YH⟩
     ·rcases h.ubv high with ⟨V,j⟩|⟨V,j,YB,o⟩|⟨V,j,YB,o⟩|⟨V,j,YB,o,YG⟩|⟨V,j,YB,o,YG⟩
      ·linarith only[A,F,O,E,M,N,h.pay.floor,n,B,R,l,I,D,P,j]
      ·linarith only[A,F,O,E,M,C,N,f,yn,ya,R,l,I,D,V,o]
      ·linarith only[A,F,O,M,N,f,yn,ya,B,l,I,D,P,V,j,o]
      ·linarith only[A,F,O,E,C,N,f,g,B,l,I,D,V,j,o]
      ·linarith only[A,F,O,E,C,N,f,g,B,l,I,D,V,j,o]
     ·linarith only[A,F,O,M,N,K,h.pay.floor,g,B,R,I,D,P,YA,YH]
    ·linarith only[A,F,O,E,M,C,N,K,h.pay.floor,n,B,R,l,I,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,O,E,M,C,U,N,J,K,f,n,B,R,la,I,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,O,E,M,C,U,N,J,K,f,n,cm,B,R,la,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,O,E,M,C,U,N,J,K,f,n,B,R,la,I,d]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6008 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 1024 d C E → 0≤d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6008 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,731563495,2546254167,-3277817522,218838687,0,2180425726,4000000010,54709673,404789421,-2180425596,4000000002,363404287,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z190k19⟩
 dsimp only [F6008,holds,coords,R6008,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1263k0:Rules53 .p 1024 ⟨157709071,133235011,-245700226,60459015,62391223,-122850098,-39727615,0,18951987,190121014,0,16248159,-30163671,153171,1228145,2521983,2947544⟩:=by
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
  rcases cost with ⟨B,C,E,Q⟩|⟨B,C,E,Q,d⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C,E⟩|⟨B,C⟩
  ·rcases h.vCases with U|⟨U,l,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨R,N⟩|⟨R,N⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩
    ·linarith only[A,D,h.q.hs,G,K,f,g,P,B,C,E,Q,U,R]
    ·rcases step53 i (0) with x|x
     ·linarith only[A,h.q.hs,h.b0,G,K,re,f,m,P,B,C,E,Q,U]
     ·linarith only[A,h.q.hv.2,W,h.q.hs,h.so,K,f,m,o,B,C,E,Q,x]
    ·linarith only[A,O,D,G,K,f,m,P,B,C,E,Q,U,N,S]
    ·linarith only[A,O,D,G,K,f,m,P,B,C,E,Q,U,N,S]
    ·linarith only[A,O,D,G,K,f,m,P,B,C,E,Q,U,N,S]
    ·linarith only[A,O,D,G,K,f,m,P,B,C,E,Q,U,N,S]
    ·linarith only[A,O,D,G,K,f,m,P,B,C,E,Q,U,N,S]
   ·linarith only[A,D,G,K,F,f,o,V,s,B,C,E,Q,U]
  ·linarith only[A,D,G,F,f,g,V,P,s,B,C,E,Q,d]
  ·rcases h.noGPay with U|⟨U,l⟩|U
   ·linarith only[I,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,B,U]
   ·linarith only[A,J,M,I,D,W,G,K,f,V,P,B,C,U]
   ·rcases h.ucJ with ⟨R,N⟩|⟨R,N⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩|⟨R,N,S,j⟩
    ·linarith only[A,J,M,I,D,W,G,K,f,V,P,B,C,R]
    ·linarith only[A,J,M,D,G,K,h.limit,f,m,uv,o,V,B,C,N]
    ·linarith only[A,J,M,I,D,W,G,K,f,m,V,P,B,C]
    ·linarith only[A,J,M,I,D,W,G,K,f,m,V,P,B,C]
    ·linarith only[A,J,M,I,D,W,G,K,f,m,V,P,B,C]
    ·linarith only[A,J,M,I,D,G,K,f,m,g,V,P,B,C]
    ·linarith only[A,J,M,I,D,G,K,f,m,g,V,P,B,C]
  ·linarith only[A,J,M,I,D,W,G,F,f,V,P,B,C,E]
  ·linarith only[A,J,M,I,D,W,G,K,F,f,V,P,B,C]
  ·linarith only[A,J,O,D,G,K,F,m,o,s,n,B,C,E]
  ·linarith only[A,J,M,O,D,G,F,m,o,s,n,B,C,E]
  ·linarith only[A,J,M,O,D,G,K,F,m,o,s,n,B,C]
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
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,D⟩|⟨C,B,D⟩|⟨C,B⟩
  ·rcases hf with I|I
   ·linarith only[O,F,E,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,A,M,K,N,J,B,I]
   ·linarith only[O,F,h.q.he.1,E,h.b0,h.so,h.cz,A,P,Q,K,N,J,C,B,I]
  ·linarith only[O,F,E,h.b0,h.so,h.cz,A,M,K,N,J,gr,her,B,D]
  ·linarith only[F,E,h.b0,h.so,h.cz,A,M,K,J,ef,gr,her,C,B,D]
  ·linarith only[O,F,E,h.q.hv.2,h.bi,h.cz,A,M,K,J,hw,gr,her,C,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,I⟩|⟨D,I,K,Q⟩|⟨D,I,K,Q⟩|⟨D,I,K⟩
   ·rcases nu with C|C
    ·linarith only[F,E,B,P,N,O,A,W,V,S,R,hs,hL,hX,D,I,C]
    ·linarith only[F,B,j,P,N,O,A,U,S,R,hs,hL,hX,D,I,C]
   ·rcases nu with C|C
    ·linarith only[F,E,B,P,N,O,A,W,V,S,R,hs,D,I,K,Q,C]
    ·linarith only[F,B,j,P,N,O,A,U,S,R,hs,D,I,K,Q,C]
   ·rcases nu with C|C
    ·linarith only[F,E,B,P,N,O,A,W,V,S,R,hs,D,I,K,Q,C]
    ·linarith only[F,B,j,P,N,O,A,U,S,R,hs,D,I,K,Q,C]
   ·rcases nu with C|C
    ·linarith only[F,E,B,P,N,O,A,V,m,n,R,hs,rv,lmu,xmu,J,K,C]
    ·linarith only[F,E,B,P,N,O,A,U,o,hs,rv,J,D,I,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[E,B,P,N,O,A,W,V,f,R,hs,hX,lmu,xmu,J,y,D]
   ·linarith only[E,B,P,N,O,A,U,f,R,hs,rv,lmu,xmu,J,y,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with K|⟨K,d⟩|⟨K,d⟩|⟨K,d⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,F,N,j⟩|⟨D,F,N⟩|⟨D,F,N⟩|⟨D,F⟩|⟨D,F,N,j⟩|⟨D,F,N⟩|⟨D,F,N,_⟩|⟨D,F⟩
   ·linarith only[V,h.q.hv.2,h.q.ha,W,f,l,hw,A,D]
   ·linarith only[V,h.q.hv.2,h.q.ha,W,f,l,hw,A,D]
   ·linarith only[C,J,V,W,f,M,B,n,av,l,m,hw,A,D,F,N]
   ·linarith only[C,O,J,E,I,W,f,M,B,n,av,l,m,A,D,F]
   ·rcases ubS h.q.hp (by decide) (409) with R|R
    ·linarith only[C,V,W,f,M,B,n,av,l,m,A,D,F,N,j,R]
    ·rcases h.ueM high with ⟨P,U⟩|P|⟨P,U,x,g⟩|⟨P,U,x,g⟩
     ·linarith only[C,E,I,W,f,M,av,m,A,K,D,F,N,j,R,P]
     ·linarith only[C,E,I,S,M,B,s,m,A,K,D,F,N,j,R,P]
     ·linarith only[C,E,I,W,f,M,n,s,l,m,A,D,F,N,j,U]
     ·linarith only[C,h.q.he.2,I,V,W,f,M,n,s,l,A,D,F,N,j,x]
   ·rcases ubS h.q.hp (by decide) (358) with R|R
    ·rcases step53 i (0) with P|P
     ·linarith only[C,O,V,W,M,B,n,av,l,A,la,D,F,N,R,P]
     ·linarith only[C,O,V,W,f,M,B,s,yn,ya,l,m,A,D,F,N,P]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[C,O,E,I,S,M,B,s,ay,m,A,K,D,F,N,R,P]
     ·linarith only[C,O,E,I,W,f,M,B,s,ya,l,m,A,D,F,N,P]
   ·rcases h.vCases with R|⟨R,YD,YK,YJ,YI,YH⟩
    ·rcases h.ubv high with ⟨P,U⟩|⟨P,U,x,g⟩|⟨P,U,x,g⟩|⟨P,U,x,g,YE⟩|⟨P,U,x,g,YE⟩
     ·linarith only[C,J,E,I,S,M,av,A,Q,lm,K,D,F,N,R,P]
     ·linarith only[C,J,E,I,S,M,n,s,A,Q,K,D,F,N,R,U]
     ·linarith only[C,J,I,S,M,n,s,yn,ya,A,lm,K,D,F,N,R,U]
     ·linarith only[C,J,E,S,M,n,s,m,A,lm,K,D,F,N,R,U]
     ·linarith only[C,J,E,S,M,n,s,m,A,lm,K,D,F,N,R,U]
    ·linarith only[C,J,I,S,M,B,m,A,Q,K,D,F,N,R,YD,YH]
   ·rcases se K D with ⟨R,YD⟩|R
    ·simp only at YD
     rcases h.vCases with P|⟨P,U,x,g,YE,YG⟩
     ·rcases h.ubv high with ⟨YA,o⟩|⟨YA,o,YC,YB⟩|⟨YA,o,YC,YB⟩|⟨YA,o,YC,YB,YF⟩|⟨YA,o,YC,YB,YF⟩
      ·linarith only[C,O,J,E,I,S,M,av,A,Q,lm,K,D,F,P,YA]
      ·linarith only[C,O,J,E,I,S,M,n,s,A,Q,K,D,F,P,o]
      ·linarith only[C,O,J,I,S,M,n,s,yn,ya,A,lm,K,D,F,P,o]
      ·linarith only[C,O,J,E,S,M,n,s,m,A,lm,K,D,F,P,o]
      ·linarith only[C,O,J,E,S,M,n,s,m,A,lm,K,D,F,P,o]
     ·linarith only[C,O,J,I,S,M,B,m,A,Q,K,D,F,P,U,YG]
    ·linarith only[C,O,J,I,h.q.hv.2,S,M,B,s,m,Q,high.w5,K,F,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,J,E,I,W,f,M,B,n,av,m,A,Q,K,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,J,E,I,W,f,M,B,n,av,cm,m,A,Q,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,J,E,I,W,f,M,B,n,av,cm,m,A,Q,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6014 (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F6014 z:=by
 have h:=pay ⟨157709071,133235011,-245700226,60459015,62391223,-122850098,-39727615,0,18951987,190121014,0,16248159,-30163671,153171,1228145,2521983,2947544⟩ ⟨by decide,by decide,by decide,cast76xa1263k0⟩
 dsimp only [F6014,holds,coords,R6014,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa791k0:Rules53 .f 64 ⟨216386233,130408842,-274474458,46753631,126500352,-85280668,-55608085,-18008313,23447747,124262970,0,53454418,-40997590,0,4883553,0,724828⟩:=by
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
  rcases cost with ⟨E,B,x,I⟩|⟨E,B⟩|⟨tn71,B⟩
  ·rcases h.vCases with C|⟨C,O,m,j,f,V⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with G|G
    ·linarith only[D,J,h.q.hs,K,A,S,M,N,hz.hw,B,I,C,G]
    ·rcases ubS h.q.hp (by decide) (0) with R|R
     ·linarith only[D,K,h.so,A,F,P,M,N,E,B,I,C,G,R]
     ·linarith only[D,h.q.he.2,J,K,h.so,F,o,n,P,E,B,I,C,R]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with G|G
    ·linarith only[D,J,K,A,S,W,M,s,E,B,I,C,G]
    ·linarith only[P,O,G]
  ·rcases h.noGPay with C|⟨C,O⟩|C
   ·linarith only[D,Q,h.q.hv.1,h.q.hv.2,K,F,o,n,P,W,hz.hw,E,B,C]
   ·linarith only[D,Q,h.q.he.1,J,h.q.hr,K,F,S,P,M,N,E,B,C]
   ·linarith only[D,Q,h.q.he.1,J,h.q.hr,K,A,F,S,P,M,N,E,B]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with C|⟨C,O,m,j,f,V⟩
   ·linarith only[D,Q,h.q.he.2,K,A,F,S,d,P,W,U,B,tf,C]
   ·linarith only[D,Q,J,K,A,P,W,s,U,B,tf,C,O,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,O,P,M,D,V,I,N,Q,K,C,U,F,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.limit,D,I,C,F,E,gr,her,A]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,D,C,F,E,hw,ef,gr,her,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,E⟩|⟨B,E,S,N⟩|⟨B,E,S,N⟩|⟨B,E,S⟩
   ·rcases nu with D|D
    ·linarith only[F,C,h.q.ha,K,J,A,U,V,P,R,Q,hs,hL,B,E,D]
    ·linarith only[F,C,m,K,J,A,O,W,P,R,Q,hs,hL,B,E,D]
   ·rcases nu with D|D
    ·linarith only[F,C,h.q.ha,K,J,A,U,V,P,R,Q,hs,B,E,N,D]
    ·linarith only[F,C,m,K,J,A,O,W,P,R,Q,hs,B,E,N,D]
   ·rcases nu with D|D
    ·linarith only[F,C,h.q.ha,K,J,A,U,V,P,R,Q,hs,B,E,N,D]
    ·linarith only[F,C,m,K,J,A,O,W,P,R,Q,hs,B,E,N,D]
   ·linarith only[F,n,C,K,J,A,O,f,P,Q,hs,rv,I,B,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[n,C,h.q.hs,K,J,A,U,V,P,j,hs,rv,lmu,I,y,B]
   ·linarith only[n,C,K,J,O,o,f,P,j,Q,hs,rv,lmu,I,y,B]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,F,I,x⟩|⟨C,F,I⟩|⟨C,F,I⟩|⟨C,F⟩|⟨C,F,I,x⟩|⟨C,F,I⟩|⟨C,F,I,_⟩|⟨C,F⟩
   ·linarith only[P,h.q.hv.2,R,h.b0,V,g,hw,A,C]
   ·linarith only[P,h.q.hv.2,R,h.b0,V,g,hw,A,C]
   ·linarith only[E,P,R,V,B,o,U,g,j,hw,A,la,C,F,I]
   ·linarith only[E,O,J,R,M,V,B,o,U,g,j,A,la,C,F]
   ·rcases ubS h.q.hp (by decide) (25) with K|K
    ·linarith only[E,P,R,V,B,o,U,g,j,A,la,C,F,x,K]
    ·linarith only[E,Q,J,M,V,m,o,U,j,A,D,C,F,x,K]
   ·rcases ubS h.q.hp (by decide) (22) with K|K
    ·rcases step53 i (0) with N|N
     ·linarith only[E,O,P,h.b0,B,un,o,U,g,A,la,C,I,K,N]
     ·linarith only[E,O,P,R,V,m,o,U,g,j,A,la,C,I,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[E,O,Q,J,M,m,o,ay,j,A,D,C,I,K,N]
     ·linarith only[E,O,J,M,V,m,o,U,j,A,D,C,I,K,N]
   ·rcases h.vCases with K|⟨K,d,YH,YG,YF,YD⟩
    ·rcases h.ubv high with ⟨N,f⟩|⟨N,f,YA,l⟩|⟨N,f,YA,l⟩|⟨N,f,YA,l,YC⟩|⟨N,f,YA,l,YC⟩
     ·linarith only[E,Q,M,o,U,j,A,S,lm,D,C,F,I,K,N]
     ·rcases ubS h.q.hp (by decide) (21) with n|n
      ·linarith only[E,P,R,M,m,U,A,S,lm,D,C,F,I,N,n]
      ·linarith only[E,Q,J,M,m,U,A,D,C,F,I,K,N,f,n]
     ·rcases ubS h.q.hp (by decide) (21) with n|n
      ·linarith only[E,R,M,m,U,A,lm,D,C,F,I,K,N,f,n]
      ·linarith only[E,J,M,m,U,A,YB,D,C,F,I,K,N,f,n]
     ·linarith only[E,Q,M,m,U,j,A,lm,D,C,F,I,K,N,f]
     ·linarith only[E,Q,M,m,U,j,A,lm,D,C,F,I,K,N,f]
    ·linarith only[E,J,M,B,U,j,A,S,D,C,F,I,K,d,YD]
   ·rcases se D C with ⟨K,d⟩|K
    ·simp only at d
     linarith only[E,O,J,M,B,m,uv,U,j,A,S,YB,D,C,d]
    ·linarith only[E,O,J,M,B,m,uv,U,j,A,S,YB,D,F,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 D with s|⟨s,YE⟩|s
   ·linarith only[O,J,R,M,V,B,o,U,j,A,la,D,W,y,s]
   ·linarith only[J,R,M,V,B,o,U,j,A,la,D,W,y,s,YE]
   ·linarith only[O,J,M,B,m,uv,U,j,A,S,YB,D,W,y,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,Q,J,P,M,V,B,m,o,U,cm,A,S,D,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,Q,J,M,V,B,m,o,U,A,S,lm,D,W,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6025 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F6025 z:=by
 have h:=pay ⟨216386233,130408842,-274474458,46753631,126500352,-85280668,-55608085,-18008313,23447747,124262970,0,53454418,-40997590,0,4883553,0,724828⟩ ⟨by decide,by decide,by decide,cast76xa791k0⟩
 dsimp only [F6025,holds,coords,R6025,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa731k0:Rules53 .f 256 ⟨48460301,4988350,-98951796,22731854,26744169,-49475883,-8732230,7994089,12183109,93963976,0,1011851,-19506515,0,1362304,0,468580⟩:=by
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
  rcases cost with ⟨C,B,YC,K⟩|⟨C,B⟩|⟨tn71,B⟩
  ·rcases h.vCases with M|⟨M,g,YF,YE,YB,YD⟩
   ·rcases h.ucJ with ⟨G,I⟩|⟨G,I⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩
    ·linarith only[A,F,E,h.so,n,f,W,O,S,C,B,K,G]
    ·rcases ubS h.q.hp (by decide) (0) with V|V
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with d|d
      ·rcases step53 i (0) with m|m
       ·linarith only[A,P,E,re,j,f,S,C,B,K,M,G,m]
       ·rcases step53 k (-1) with o|o
        ·linarith only[A,F,J,P,h.so,D,uk,x,W,C,B,K,I,o]
        ·linarith only[A,J,P,E,D,f,W,O,C,B,K,m,o]
      ·rcases step53 i (0) with m|m
       ·rcases step53 e (0) with o|o
        ·linarith only[h.limit,ya,V,d,m,o]
        ·linarith only[A,E,re,j,S,C,B,K,M,G,d,m,o]
       ·linarith only[A,F,P,E,h.so,D,W,O,C,B,K,d,m]
     ·linarith only[A,J,E,h.so,j,x,W,C,B,K,M,G,I,V]
    ·linarith only[A,Q,E,j,x,W,S,C,B,K,M,G,I,N]
    ·linarith only[A,h.q.he.2,E,j,x,W,S,C,B,K,M,G,I,N]
    ·linarith only[A,Q,E,j,x,W,S,C,B,K,M,G,I,N]
    ·linarith only[A,Q,E,j,x,W,S,C,B,K,M,G,I,N]
    ·linarith only[A,Q,E,j,x,W,S,C,B,K,M,G,I,N]
   ·rcases h.ucJ with ⟨G,I⟩|⟨G,I⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩
    ·linarith only[YB,G]
    ·linarith only[A,s,Q,E,D,n,f,O,C,B,K,M,g,I]
    ·linarith only[A,Q,E,D,n,f,W,O,l,C,B,K,M]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
     ·linarith only[A,Q,E,D,n,f,W,O,l,B,K,M,g,N]
     ·linarith only[ya,g,V]
    ·linarith only[A,Q,E,D,n,f,W,O,l,C,B,K,M]
    ·linarith only[A,Q,E,D,n,f,W,O,l,C,B,K,M]
    ·linarith only[A,Q,E,D,n,f,W,O,l,C,B,K,M]
  ·rcases h.noGPay with M|⟨M,g⟩|M
   ·linarith only[s,F,J,h.b0,h.so,az,hz.hw,C,M]
   ·linarith only[A,R,F,J,P,E,f,W,O,S,C,B,M]
   ·rcases h.ucJ with ⟨G,I⟩|⟨G,I⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩|⟨G,I,N,U⟩
    ·linarith only[A,R,s,F,P,E,f,W,O,S,C,B,G]
    ·rcases step53 p (2083) with V|V
     ·linarith only[A,R,J,E,h.limit,n,j,uv,x,W,O,C,B,I]
     ·linarith only[A,R,s,E,h.limit,n,j,uv,x,W,O,C,B,I]
    ·linarith only[A,R,s,E,n,j,f,W,O,S,hz.hw,C,B]
    ·linarith only[A,R,F,J,P,E,n,j,f,O,S,C,B]
    ·linarith only[A,R,F,J,P,E,n,j,f,O,S,C,B]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
     ·linarith only[A,R,F,J,P,E,n,j,f,O,S,C,B]
     ·linarith only[A,R,F,J,P,E,n,j,O,S,C,B,V]
    ·linarith only[A,R,F,J,P,E,n,j,f,O,S,C,B]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases ubS h.q.hp (by decide) (31) with M|M
   ·linarith only[F,W,YA,tf,M]
   ·linarith only[A,R,Q,E,h.so,j,uk,f,W,l,YA,B,M]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,O,R,K,W,S,f,N,Q,P,J,m⟩:=h.basics
  have B:=h.pay.pole.1
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,A⟩|⟨C,A⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with D|D
    ·linarith only[E,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,B,K,N,J,F,I,A,M,D]
    ·linarith only[E,h.q.hi,h.q.hv.2,h.bi,h.so,B,O,K,P,J,F,I,C,A,D]
   ·rcases more (by omega) with D|D
    ·linarith only[E,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,B,K,N,J,F,I,C,A,D]
    ·linarith only[E,h.q.hi,h.q.hv.2,h.bi,h.so,B,O,K,P,J,F,I,C,A,D]
  ·linarith only[E,h.q.hi,h.bi,h.so,O,K,N,P,J,F,I,gr,her,C,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=s;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,K⟩|⟨C,K,S,Q⟩|⟨C,K,S,Q⟩|⟨C,K,S⟩
   ·rcases nu with B|B
    ·linarith only[E,F,h.q.ha,J,I,A,R,W,P,V,O,hk,hL,C,K,B]
    ·linarith only[E,N,U,J,I,R,j,P,V,O,hk,hL,C,K,B]
   ·rcases nu with B|B
    ·linarith only[E,F,h.q.ha,J,I,A,R,W,P,V,O,hk,C,K,Q,B]
    ·linarith only[E,N,U,J,I,R,j,P,V,O,hk,C,K,Q,B]
   ·rcases nu with B|B
    ·linarith only[E,F,h.q.ha,J,I,A,R,W,P,V,O,hk,C,K,Q,B]
    ·linarith only[E,N,U,J,I,R,j,P,V,O,hk,C,K,Q,B]
   ·rcases nu with B|B
    ·linarith only[E,F,N,s,J,I,A,W,n,P,O,hk,lmu,D,S,B]
    ·linarith only[E,N,s,J,I,A,n,l,P,O,hk,D,C,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[F,h.q.hK,J,I,A,d,W,P,m,O,hs,rv,lmu,D,y,C]
   ·rcases uca nuq with B|⟨B,o⟩
    ·linarith only[N,U,J,I,R,j,P,m,O,hk,lmu,D,y,C,B]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·linarith only[F,s,J,I,R,g,P,m,O,hk,rv,D,y,C,B]
     ·linarith only[N,J,I,h.limit,R,n,x,m,O,hk,rv,D,y,B,o,f]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with D|⟨D,V⟩|⟨D,V⟩|⟨D,V⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,F,YA⟩|⟨C,I,F⟩|⟨C,I,F⟩|⟨C,I⟩|⟨C,I,F,YA⟩|⟨C,I,F⟩|⟨C,I,F,_⟩|⟨C,I⟩
   ·linarith only[R,h.q.hv.2,O,h.b0,S,g,hw,A,C]
   ·linarith only[R,h.q.hv.2,O,h.b0,S,g,hw,A,C]
   ·linarith only[E,R,O,S,j,o,n,g,W,hw,A,la,C,I,F]
   ·linarith only[E,K,B,O,M,S,P,j,o,n,g,W,A,C,I]
   ·linarith only[E,B,O,M,S,P,j,o,n,g,W,A,C,I,YA]
   ·rcases ubS h.q.hp (by decide) (89) with N|N
    ·linarith only[E,K,R,O,S,j,o,n,g,W,A,la,C,F,N]
    ·rcases h.ueM high with ⟨Q,s⟩|Q|⟨Q,s,YC,YE⟩|⟨Q,s,YC,YE⟩
     ·linarith only[E,K,B,J,M,S,o,ay,W,A,D,C,F,N,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
      ·linarith only[E,K,B,J,M,j,o,n,W,A,D,C,F,N,Q]
      ·linarith only[ya,Q,f]
     ·rcases h.vCases with f|⟨f,YF,YL,YK,YJ,YI⟩
      ·rcases ubS h.q.hp (by decide) (90) with YB|YB
       ·linarith only[E,K,R,M,S,j,ay,g,W,A,C,F,Q,s,YB]
       ·linarith only[E,K,B,M,S,j,ay,W,A,D,C,F,Q,f,YB]
      ·linarith only[s,YF]
     ·linarith only[E,K,h.q.he.2,R,h.b0,M,S,j,ay,g,A,C,F,Q,YC]
   ·rcases h.ubv high with ⟨N,U⟩|⟨N,U,l,YD⟩|⟨N,U,l,YD⟩|⟨N,U,l,YD,YG⟩|⟨N,U,l,YD,YG⟩
    ·linarith only[E,J,M,o,n,ay,W,A,m,d,D,C,I,F,N]
    ·linarith only[E,B,R,M,j,n,W,A,m,D,C,I,F,N,U]
    ·rcases h.vCases with Q|⟨Q,s,YC,YE,YN,YM⟩
     ·rcases ubS h.q.hp (by decide) (85) with f|f
      ·linarith only[E,O,M,j,n,A,d,D,C,I,F,N,U,Q,f]
      ·linarith only[E,J,M,j,ay,A,high.w5,D,C,I,F,N,U,Q,f]
     ·linarith only[h.q.he.2,J,m,l,Q,s]
    ·linarith only[E,B,J,M,j,ay,W,A,d,D,C,I,F,N,U]
    ·linarith only[E,B,J,M,j,ay,W,A,d,D,C,I,F,N,U]
   ·rcases se D C with ⟨N,U⟩|N
    ·simp only at U
     linarith only[E,K,B,J,M,j,o,n,W,A,m,d,D,C,U]
    ·linarith only[E,K,B,J,M,j,o,n,W,A,m,d,D,I,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 D with x|⟨x,YH⟩|x
   ·linarith only[K,B,J,O,M,S,j,o,n,W,A,D,V,y,x]
   ·linarith only[B,O,M,S,P,j,o,n,W,A,D,V,y,x,YH]
   ·linarith only[K,B,J,M,j,o,n,W,A,m,d,D,V,y,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,B,J,O,M,S,P,o,n,cm,W,A,d,D,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,B,J,O,M,S,P,o,n,W,A,d,D,V,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6030 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F6030 z:=by
 have h:=pay ⟨48460301,4988350,-98951796,22731854,26744169,-49475883,-8732230,7994089,12183109,93963976,0,1011851,-19506515,0,1362304,0,468580⟩ ⟨by decide,by decide,by decide,cast76xa731k0⟩
 dsimp only [F6030,holds,coords,R6030,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb136k19:Rules53 .f 256 ⟨88127448,88127448,-82842002,18795400,48511960,-53368435,-4486914,0,4000000010,250690627,1164114,22012492,-35578804,4000000002,2329413,0,875375⟩:=by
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
  rcases cost with ⟨D,C,YA,R⟩|⟨D,C⟩|⟨tn71,C⟩
  ·rcases h.ucJ with ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,j,n⟩|⟨N,Q,j,n⟩|⟨N,Q,j,n⟩|⟨N,Q,j,n⟩|⟨N,Q,j,n⟩
   ·linarith only[A,B,F,O,re,m,uk,M,J,D,C,R,N]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
    ·linarith only[A,B,G,h.q.hs,F,O,m,W,M,J,D,C,R]
    ·linarith only[A,B,G,F,O,K,m,W,ya,M,J,D,C,R,P]
   ·linarith only[A,B,F,O,m,W,x,M,J,D,C,R,Q,j]
   ·linarith only[A,B,F,O,m,W,x,M,J,D,C,R,Q,j]
   ·linarith only[A,B,F,O,m,W,x,M,J,D,C,R,Q,j]
   ·linarith only[A,U,B,F,W,x,J,D,C,R,N,Q,j,n]
   ·rcases ubS h.q.hp (by decide) (0) with P|P
    ·linarith only[U,D,Q,j,P]
    ·linarith only[A,B,F,m,W,uv,J,kz,D,C,R,Q,n,P]
  ·rcases h.noGPay with N|⟨N,Q⟩|N
   ·linarith only[I,G,h.q.hv.2,h.b0,h.so,az,hz.hw,D,N]
   ·linarith only[A,E,I,G,o,F,av,x,M,J,D,C,N,Q]
   ·rcases h.ucJ with ⟨P,f⟩|⟨P,f⟩|⟨P,f,s,V⟩|⟨P,f,s,V⟩|⟨P,f,s,V⟩|⟨P,f,s,V⟩|⟨P,f,s,V⟩
    ·linarith only[A,E,I,G,o,F,av,x,M,J,D,C,P,f]
    ·linarith only[A,E,U,B,F,K,m,W,x,M,D,C,N,f]
    ·linarith only[A,E,B,G,F,K,m,W,M,J,hz.hw,D,C,V]
    ·linarith only[A,E,B,G,o,F,K,m,W,M,J,D,C,V]
    ·linarith only[A,E,I,B,G,F,W,yn,ya,J,D,C,P,s,V]
    ·rcases step53 p (1316) with g|g
     ·rcases h.zero67 with S|S|S|⟨S,l⟩|S|S|S
      ·linarith only[P,S]
      ·linarith only[f,S]
      ·linarith only[A,E,I,B,F,K,m,W,M,J,hz.hw,D,C,S]
      ·linarith only[A,E,I,B,o,F,K,m,W,M,J,D,C,l]
      ·linarith only[A,E,I,B,o,F,m,W,M,J,D,C,V,S]
      ·linarith only[A,E,I,B,o,F,K,m,W,M,J,D,C,S]
      ·linarith only[A,E,I,B,F,K,m,W,M,J,hz.hw,D,C,S]
     ·linarith only[A,E,U,B,G,F,K,m,W,M,J,C,V,g]
    ·linarith only[A,E,U,B,F,K,m,W,x,M,J,D,C,V]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases ubS h.q.hp (by decide) (31) with N|N
   ·linarith only[G,x,d,tf,N]
   ·linarith only[A,E,U,B,F,O,W,uk,x,kz,d,C,N]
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
  rcases cost with ⟨C,A⟩|⟨C,A⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with D|D
    ·linarith only[I,E,F,h.b0,h.so,h.cz,B,h.pay.pole.1,S,Q,R,K,J,N,A,M,D]
    ·linarith only[I,E,F,h.b0,h.so,h.cz,B,P,O,K,J,N,C,A,D]
   ·rcases more (by omega) with D|D
    ·linarith only[I,E,F,h.q.hv.1,h.b0,h.so,h.cz,B,h.pay.pole.1,S,Q,R,K,J,C,A,D]
    ·linarith only[I,E,F,h.b0,h.so,h.cz,B,P,O,K,J,N,C,A,D]
  ·linarith only[I,E,F,h.b0,h.so,h.cz,B,P,O,K,J,N,gr,C,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,x,P,N,O,A,B,V,W,f,S,hs,hL,F,K,E]
    ·linarith only[I,C,D,P,N,O,A,j,m,S,U,hk,hL,F,K,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,x,P,N,O,A,B,V,W,f,S,hs,F,K,Q,E]
    ·linarith only[I,C,D,P,N,O,A,j,m,S,U,hk,F,K,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,x,P,N,O,A,B,V,W,f,S,hs,F,K,Q,E]
    ·linarith only[I,C,D,P,N,O,A,j,m,S,U,hk,F,K,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,h.q.hs,P,N,O,A,B,j,V,hs,rv,lmu,J,R,E]
    ·linarith only[I,C,D,h.q.hK,P,N,O,A,B,o,n,U,J,F,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,P,N,O,A,B,o,V,n,W,f,s,hs,lmu,J,y,F]
   ·linarith only[C,D,h.q.hr,h.q.hK,P,N,O,A,B,n,s,U,lmu,J,y,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YC⟩|⟨F,YC⟩|⟨F,YC⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,O,Q,YB⟩|⟨E,O,Q⟩|⟨E,O,Q⟩|⟨E,O⟩|⟨E,O,Q,YB⟩|⟨E,O,Q⟩|⟨E,O,Q,_⟩|⟨E,O⟩
   ·linarith only[J,YG,h.q.ha,m,YD,hg,hw,A,E]
   ·linarith only[J,YG,h.q.ha,m,YD,hg,hw,A,E]
   ·linarith only[C,J,m,YD,M,K,R,g,hg,j,hw,A,la,E,O,Q]
   ·rcases ubS h.q.hp (by decide) (115) with P|P
    ·linarith only[C,N,J,m,M,K,R,g,yn,ya,hg,j,A,la,E,O,P]
    ·linarith only[C,N,B,D,m,YD,M,K,n,g,j,A,F,E,O,P]
   ·rcases ubS h.q.hp (by decide) (102) with P|P
    ·linarith only[C,J,m,M,K,R,un,g,hg,j,A,la,E,O,YB,P]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
     ·linarith only[C,B,D,M,K,n,g,ay,j,A,F,E,O,YB,P,I]
     ·linarith only[C,B,D,m,YD,M,K,n,g,j,A,F,E,O,YB,P]
   ·rcases ubS h.q.hp (by decide) (89) with P|P
    ·linarith only[C,N,J,m,M,K,R,un,g,hg,j,A,la,E,Q,P]
    ·rcases h.ueM high with ⟨I,U⟩|I|⟨I,U,o,f⟩|⟨I,U,o,f⟩
     ·linarith only[C,N,B,D,m,YD,M,K,g,j,A,F,E,Q,P,I]
     ·linarith only[C,N,B,D,M,K,n,g,j,A,F,E,Q,P,I]
     ·rcases ubS h.q.hp (by decide) (90) with S|S
      ·linarith only[C,N,J,m,YD,M,K,n,hg,j,A,E,Q,I,U,S]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with x|x
       ·linarith only[C,N,B,D,M,K,n,ay,j,A,F,E,Q,I,S,x]
       ·linarith only[C,N,B,D,m,YD,M,K,n,j,F,E,Q,I,S]
     ·linarith only[C,N,h.q.he.2,D,J,m,YD,M,h.pay.floor,n,hg,A,E,Q,I,o]
   ·rcases h.ubv high with ⟨P,W⟩|⟨P,W,YF,d⟩|⟨P,W,YF,d⟩|⟨P,W,YF,d,YJ⟩|⟨P,W,YF,d,YJ⟩
    ·linarith only[C,B,D,M,g,j,A,V,s,F,E,O,Q,P,W]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·linarith only[C,J,M,n,yn,ya,hg,j,A,V,E,O,Q,P,d,I]
     ·rcases h.ueM high with ⟨S,YA⟩|S|⟨S,YA,YE,l⟩|⟨S,YA,YE,l⟩
      ·linarith only[P,S]
      ·linarith only[C,B,D,M,n,j,A,F,E,O,Q,P,d,I,S]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with x|x
       ·linarith only[ay,YA,x]
       ·linarith only[C,B,D,M,n,j,A,F,E,O,Q,P,W,I,l]
      ·linarith only[C,D,M,n,j,A,F,E,O,Q,P,W,I,YE,l]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·rcases step53 e (0) with S|S
      ·linarith only[D,hg,V,s,W,YF,I,S]
      ·linarith only[C,D,M,n,A,V,s,F,E,O,Q,P,d,I,S]
     ·rcases h.ueM high with ⟨S,YA⟩|S|⟨S,YA,YE,l⟩|⟨S,YA,YE,l⟩
      ·linarith only[P,S]
      ·linarith only[D,A,V,F,W,YF,I,S]
      ·linarith only[C,D,M,n,j,A,F,E,O,Q,P,W,I,YE,l]
      ·rcases h.vCases with x|⟨x,YI,YN,YM,YL,YK⟩
       ·linarith only[C,D,M,n,A,high.w5,F,E,O,Q,P,W,I,l,x]
       ·linarith only[YA,YI]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·linarith only[J,YG,hg,j,A,s,W,I]
     ·linarith only[C,B,D,M,n,j,A,s,F,E,O,Q,P,d,I]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·linarith only[J,YG,hg,j,A,s,W,I]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
      ·linarith only[B,ay,A,F,W,I,S]
      ·linarith only[C,B,D,M,n,j,A,s,F,E,O,Q,P,d,I]
   ·rcases se F E with ⟨P,W⟩|P
    ·simp only at W
     rcases h.ubv high with ⟨I,U⟩|⟨I,U,o,f⟩|⟨I,U,o,f⟩|⟨I,U,o,f,YH⟩|⟨I,U,o,f,YH⟩
     ·linarith only[C,N,B,D,M,g,j,A,V,s,F,E,W,I,U]
     ·linarith only[C,N,B,D,J,M,n,A,V,F,E,W,I,U,f]
     ·linarith only[C,N,D,M,n,j,V,high.w5,s,F,E,W,I,U,f]
     ·linarith only[C,N,B,J,M,n,j,A,s,F,E,W,I,U,f]
     ·linarith only[C,N,B,J,M,n,j,A,s,F,E,W,I,U,f]
    ·rcases h.ubv high with ⟨I,U⟩|⟨I,U,o,f⟩|⟨I,U,o,f⟩|⟨I,U,o,f,YH⟩|⟨I,U,o,f,YH⟩
     ·linarith only[C,N,B,D,M,g,j,A,V,s,F,O,P,I,U]
     ·linarith only[C,N,B,D,J,M,n,A,V,F,O,P,I,U,f]
     ·linarith only[C,N,D,M,n,j,V,high.w5,s,F,O,P,I,U,f]
     ·linarith only[C,N,B,J,M,n,j,A,s,F,O,P,I,U,f]
     ·linarith only[C,N,B,J,M,n,j,A,s,F,O,P,I,U,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,B,D,m,M,K,R,un,g,j,A,s,la,F,YC,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,B,D,m,M,K,R,un,g,cm,j,A,s,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,B,D,m,M,K,R,un,g,j,A,s,la,F,YC,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6043 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F6043 z:=by
 have h:=pay ⟨88127448,88127448,-82842002,18795400,48511960,-53368435,-4486914,0,4000000010,250690627,1164114,22012492,-35578804,4000000002,2329413,0,875375⟩ ⟨by decide,by decide,by decide,cast76xb136k19⟩
 dsimp only [F6043,holds,coords,R6043,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb468k5:Rules53 .p 256 ⟨6506038,500,-17174494,2367432,6219940,-8587232,-2267393,0,4000000010,17938750,188671,829903,-2871998,4000000002,96199,223275,302917⟩:=by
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
  rcases cost with ⟨B,C,O,U⟩|⟨B,C,O,U,YC⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  ·rcases h.vCases with P|⟨P,YB,YM,YL,YK,YJ⟩
   ·rcases h.ucJ with ⟨M,R⟩|⟨M,R⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩
    ·rcases ubS h.modT (by decide) (0) with s|s
     ·linarith only[A,G,K,E,uk,o,n,S,B,C,O,U,P,M,s]
     ·linarith only[A,D,G,d,K,E,g,o,n,S,B,C,O,U,s]
    ·rcases ubS h.q.hp (by decide) (0) with s|s
     ·rcases step53 i (0) with W|W
      ·linarith only[A,V,G,K,E,re,x,S,B,C,O,U,P,M,W]
      ·rcases step53 k (-1) with YA|YA
       ·linarith only[A,D,F,V,d,K,E,Q,uk,o,B,C,O,U,YA]
       ·linarith only[A,F,V,G,K,E,Q,o,n,B,C,O,U,W,YA]
     ·linarith only[A,G,d,K,E,x,o,S,B,C,O,U,P,M,s]
    ·linarith only[A,G,d,K,E,x,o,S,B,C,O,U,P,M,R,j]
    ·linarith only[A,G,d,K,E,x,o,S,B,C,O,U,P,M,R,j]
    ·linarith only[A,G,d,K,E,x,o,S,B,C,O,U,P,M,R,j]
    ·linarith only[A,G,d,K,E,x,o,S,B,C,O,U,P,M,R,j]
    ·linarith only[A,D,G,d,K,E,x,o,B,C,O,U,M,R,j,f]
   ·linarith only[A,h.q.hi,G,K,E,Q,g,o,n,kz,B,C,O,U,P]
  ·linarith only[A,G,d,E,Q,re,g,o,n,S,B,C,O,U,YC]
  ·rcases h.noGPay with P|⟨P,YB⟩|P
   ·linarith only[N,D,F,h.b0,d,az,hz.hw,B,P]
   ·rcases h.cash67 with M|⟨M,R⟩
    ·linarith only[P,M]
    ·linarith only[A,I,J,N,D,V,G,K,av,yn,ya,o,S,B,C,P,R]
   ·rcases h.ucJ with ⟨M,R⟩|⟨M,R⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩|⟨M,R,j,f⟩
    ·linarith only[A,I,J,N,D,F,G,K,av,n,S,az,B,C,P,R]
    ·linarith only[A,I,J,D,F,G,K,m,g,x,o,n,B,C,P,R]
    ·linarith only[A,I,J,N,D,F,V,G,K,m,x,S,B,C,M,f]
    ·linarith only[A,I,J,D,F,G,K,m,g,x,o,n,S,B,C,f]
    ·linarith only[A,I,J,D,F,V,G,K,x,o,S,B,C,M,j,f]
    ·rcases h.vCases with s|⟨s,YD,YI,YH,YG,YF⟩
     ·rcases h.zero67 with W|W|W|⟨W,YE⟩|W|W|W
      ·linarith only[M,W]
      ·linarith only[R,W]
      ·linarith only[A,I,J,N,D,F,V,G,K,m,x,S,B,C,M,W]
      ·linarith only[A,I,J,F,V,G,K,m,x,o,S,B,C,M,s,W]
      ·linarith only[A,I,J,N,D,F,V,G,K,x,S,B,C,M,f,W]
      ·linarith only[A,I,J,N,D,F,V,G,K,m,x,S,B,C,M,W]
      ·linarith only[A,I,J,F,V,G,K,m,x,o,hz.hw,B,C,M,s,W]
     ·linarith only[A,I,J,N,F,G,K,Q,g,n,B,C,P,f,s,YD]
    ·linarith only[A,I,J,D,F,G,K,m,g,x,o,n,S,B,C,f]
  ·linarith only[A,I,J,N,D,G,h.pay.floor,um,rb,o,n,S,az,B,C,O]
  ·rcases h.noGPay with P|⟨P,YB⟩|P
   ·linarith only[N,D,F,h.b0,d,az,hz.hw,B,P]
   ·linarith only[A,I,J,N,D,V,G,K,h.pay.floor,av,o,n,S,B,C,YB]
   ·linarith only[A,I,J,N,D,F,G,K,Q,x,av,n,S,B,C,P]
  ·linarith only[A,I,h.q.hi,G,K,E,x,uv,uk,o,kz,l,B,C,O]
  ·linarith only[A,I,J,h.q.hi,G,E,x,uv,uk,o,kz,l,B,C,O]
  ·rcases ubS h.q.hp (by decide) (63) with P|P
   ·linarith only[D,o,l,B,P]
   ·linarith only[A,I,J,h.q.hi,G,K,E,Q,x,uv,o,kz,B,C,P]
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
  rcases ucN cost hp with ⟨E,A⟩|⟨E,A,I⟩|⟨E,A,I⟩|⟨E,A⟩
  ·rcases hf with D|D
   ·linarith only[P,F,O,R,h.so,Q,C,B,j,S,m,N,K,M,A,D]
   ·linarith only[P,F,J,h.q.hv.1,R,h.so,Q,C,B,U,V,W,N,K,M,E,A,D]
  ·rcases hf with D|D
   ·linarith only[P,F,J,O,R,h.so,Q,C,f,S,N,K,M,A,I,D]
   ·linarith only[P,F,J,h.q.hv.1,R,h.so,Q,C,B,U,V,W,N,K,M,A,I,D]
  ·rcases hf with D|D
   ·linarith only[F,J,O,R,h.so,Q,C,f,S,N,K,M,E,A,I,D]
   ·linarith only[F,J,O,R,Q,C,B,U,N,K,M,ef,gr,E,A,I,D]
  ·linarith only[P,F,O,h.q.hv.2,R,Q,B,h.pay.floor,S,U,N,K,M,hw,her,E,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,I⟩|⟨E,I,K,Q⟩|⟨E,I,K,Q⟩|⟨E,I,K⟩
   ·rcases nu with D|D
    ·linarith only[F,C,S,P,N,O,A,B,V,W,f,U,R,hs,hL,hX,E,I,D]
    ·linarith only[F,C,P,N,O,A,o,m,j,U,R,hs,hL,hX,E,I,D]
   ·rcases nu with D|D
    ·linarith only[F,C,S,P,N,O,A,B,V,W,f,U,R,hs,E,I,K,Q,D]
    ·linarith only[F,C,P,N,O,A,o,m,j,U,R,hs,E,I,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[F,C,S,P,N,O,A,B,V,W,f,U,R,hs,E,I,K,Q,D]
    ·linarith only[F,C,P,N,O,A,o,m,j,U,R,hs,E,I,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[F,C,h.q.hi,h.q.hr,P,N,O,A,B,V,n,R,hs,lmu,xmu,J,K,D]
    ·linarith only[F,h.q.hi,P,N,O,A,B,x,n,R,hs,rv,J,E,I,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[C,S,P,N,O,A,B,V,W,f,s,R,hs,hX,lmu,xmu,J,y,E]
   ·linarith only[h.q.hi,h.q.hr,P,N,O,A,B,n,s,R,hs,rv,lmu,xmu,J,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with M|⟨M,YA⟩|⟨M,YA⟩|⟨M,YA⟩
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,F,P,x⟩|⟨E,F,P⟩|⟨E,F,P⟩|⟨E,F⟩|⟨E,F,P,x⟩|⟨E,F,P⟩|⟨E,F,P,_⟩|⟨E,F⟩
   ·linarith only[B,U,h.q.ha,h.b0,j,hg,hw,A,E]
   ·linarith only[B,U,h.q.ha,h.b0,j,hg,hw,A,E]
   ·linarith only[C,Q,B,h.b0,j,K,D,J,av,hg,n,hw,A,la,E,F,P]
   ·linarith only[C,N,Q,I,B,R,j,K,D,J,av,hg,n,A,la,E,F]
   ·rcases ubS h.q.hp (by decide) (102) with m|m
    ·rcases step53 i (0) with O|O
     ·linarith only[C,B,h.b0,K,D,J,un,av,hg,A,la,E,F,P,x,m,O]
     ·rcases ubS h.q.hp (by decide) (101) with S|S
      ·linarith only[d,B,U,h.q.ha,h.b0,j,hg,A,E,S]
      ·linarith only[C,B,R,j,K,D,l,av,n,A,M,E,F,P,x,O,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[C,I,o,R,K,D,l,av,ay,n,A,M,E,F,P,x,m,O]
     ·rcases h.cash67 with S|⟨S,YB⟩
      ·linarith only[C,I,o,R,j,K,D,l,ya,hg,n,A,E,F,P,x,O,S]
      ·rcases h.uCases with g|⟨g,YH,YG,YN,YM⟩
       ·linarith only[C,I,o,R,j,K,D,ya,hg,n,A,E,F,P,x,O,S,g]
       ·linarith only[C,I,B,R,j,K,D,uv,hg,n,A,E,F,P,x,S,YG]
   ·rcases ubS h.q.hp (by decide) (89) with m|m
    ·linarith only[C,N,B,h.b0,K,D,J,av,yn,ya,hg,n,A,la,E,F,P,m]
    ·rcases h.ueM high with ⟨O,V⟩|O|⟨O,V,s,f⟩|⟨O,V,s,f⟩
     ·rcases ubS h.modT (by decide) (0) with S|S
      ·linarith only[C,N,I,B,R,j,K,D,av,hg,n,A,E,F,P,O,S]
      ·linarith only[C,N,I,o,R,j,K,D,av,n,A,M,E,F,P,m,S]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
      ·rcases h.cash67 with g|⟨g,YH⟩
       ·linarith only[C,N,I,o,R,K,D,l,n,A,M,E,F,P,m,O,g]
       ·linarith only[C,N,I,o,R,K,D,av,n,A,M,E,F,P,m,O,g]
      ·linarith only[ya,O,S]
     ·rcases ubS h.q.hp (by decide) (90) with S|S
      ·linarith only[C,N,B,R,j,K,D,l,hg,n,A,E,F,P,O,V,S]
      ·linarith only[C,N,I,o,R,j,K,D,l,n,M,E,F,P,O,S]
     ·linarith only[C,N,d,B,U,h.b0,j,K,h.pay.floor,l,hg,A,E,F,P,O,s]
   ·rcases h.vCases with m|⟨m,YE,YQ,YP,YO,YL⟩
    ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,s,f⟩|⟨O,V,s,f⟩|⟨O,V,s,f,YD⟩|⟨O,V,s,f,YD⟩
     ·linarith only[C,Q,B,U,R,K,h.pay.floor,av,n,A,W,lm,M,E,F,P,V]
     ·linarith only[C,Q,B,U,R,K,l,n,A,W,M,E,F,P,O,V,f]
     ·linarith only[C,Q,d,R,K,l,yn,ya,A,lm,M,E,F,P,m,O,V,f]
     ·linarith only[C,Q,I,B,R,K,l,n,A,lm,M,E,F,P,O,V,f]
     ·linarith only[C,Q,I,B,R,K,l,n,A,lm,M,E,F,P,O,V,f]
    ·linarith only[C,Q,U,R,K,J,h.pay.floor,n,A,W,M,E,F,P,m,YE,YL]
   ·rcases se M E with ⟨m,YE⟩|m
    ·simp only at YE
     rcases h.ubv high with ⟨O,V⟩|⟨O,V,s,f⟩|⟨O,V,s,f⟩|⟨O,V,s,f,YD⟩|⟨O,V,s,f,YD⟩
     ·rcases h.cash67 with S|⟨S,YB⟩
      ·linarith only[O,S]
      ·linarith only[C,N,Q,I,o,R,K,av,n,A,W,lm,M,E,F,O,YB]
     ·rcases h.vCases with S|⟨S,YB,YK,YJ,YI,YF⟩
      ·rcases ubS h.q.hp (by decide) (84) with g|g
       ·linarith only[d,B,U,h.q.ha,hg,lm,g]
       ·rcases step53 i (0) with YC|YC
        ·linarith only[C,N,Q,I,R,K,l,yn,ya,A,M,E,F,O,V,f,S,YC]
        ·linarith only[C,N,Q,U,R,K,l,n,A,M,E,F,O,V,f,g,YC]
      ·linarith only[C,N,Q,U,R,K,J,n,A,W,M,E,F,f,S,YB,YF]
     ·rcases h.vCases with S|⟨S,YB,YK,YJ,YI,YF⟩
      ·linarith only[C,N,Q,d,R,K,l,yn,ya,A,lm,M,E,F,O,V,f,S]
      ·linarith only[d,o,W,s,S,YB]
     ·linarith only[C,N,Q,I,B,R,K,l,n,A,lm,M,E,F,O,V,f]
     ·linarith only[C,N,Q,I,B,R,K,l,n,A,lm,M,E,F,O,V,f]
    ·linarith only[C,N,Q,B,U,R,K,J,h.pay.floor,av,n,A,W,lm,M,F,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,Q,I,B,R,j,K,D,J,av,n,A,W,la,M,YA,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,Q,I,B,R,j,K,D,J,av,cm,n,A,W,la,M,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,Q,I,B,R,j,K,D,J,av,cm,n,A,W,la,YA,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6050 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F6050 z:=by
 have h:=pay ⟨6506038,500,-17174494,2367432,6219940,-8587232,-2267393,0,4000000010,17938750,188671,829903,-2871998,4000000002,96199,223275,302917⟩ ⟨by decide,by decide,by decide,cast76xb468k5⟩
 dsimp only [F6050,holds,coords,R6050,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa3k0:Rules53 .a 1024 ⟨25529238,25529238,-32126984,7459716,18511766,-25971342,1784587,0,4000000010,66910786,646011,4431917,-17443415,5734731,822004,0,943701⟩:=by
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
  rcases cost with ⟨B,C,S,G⟩|⟨B,C,S,G,YC⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C,S⟩|⟨B,C⟩
  ·rcases h.ucJ with ⟨K,Q⟩|⟨K,Q⟩|⟨K,Q,W,s⟩|⟨K,Q,W,s⟩|⟨K,Q,W,s⟩|⟨K,Q,W,s⟩|⟨K,Q,W,s⟩
   ·rcases ubS h.modT (by decide) (0) with M|M
    ·linarith only[A,O,I,E,F,D,uk,N,B,C,G,K,M]
    ·rcases step53 i (0) with o|o
     ·linarith only[A,E,h.q.hK,h.b0,h.bi,F,D,g,N,P,B,C,G,M]
     ·linarith only[A,E,h.q.hK,F,D,g,j,N,B,C,G,M,o]
   ·rcases ubS h.q.hp (by decide) (0) with M|M
    ·rcases step53 i (0) with o|o
     ·linarith only[A,n,h.b0,h.bi,F,D,re,g,f,N,P,B,C,G]
     ·rcases step53 k (-1) with YB|YB
      ·linarith only[A,R,n,F,D,l,uk,j,B,C,G,o,YB]
      ·linarith only[A,E,n,F,D,l,j,N,B,C,G,o,YB]
    ·linarith only[A,I,h.b0,h.so,F,D,g,f,j,N,B,C,G,M]
   ·linarith only[A,I,F,D,f,j,N,P,B,C,G,K,Q,W]
   ·linarith only[A,I,F,D,f,j,N,P,B,C,G,K,Q,W]
   ·linarith only[A,I,F,D,f,j,N,P,B,C,G,K,Q,W]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with M|M
    ·linarith only[A,O,I,F,f,j,P,B,C,G,K,Q,W,s]
    ·linarith only[A,O,I,F,D,f,ya,j,P,B,C,G,K,Q,M]
   ·linarith only[A,O,E,F,f,j,P,B,C,G,K,Q,W,s]
  ·linarith only[A,I,E,h.b0,h.so,D,l,g,N,P,B,C,G,YC]
  ·rcases h.noGPay with K|⟨K,Q⟩|K
   ·linarith only[U,E,R,h.b0,h.so,az,hz.hw,B,K]
   ·linarith only[A,J,U,E,R,n,F,h.pay.floor,av,N,P,B,C,Q]
   ·rcases h.ucJ with ⟨M,m⟩|⟨M,m⟩|⟨M,m,x,V⟩|⟨M,m,x,V⟩|⟨M,m,x,V⟩|⟨M,m,x,V⟩|⟨M,m,x,V⟩
    ·linarith only[A,J,U,E,R,n,F,av,N,P,B,C,K,m]
    ·linarith only[A,J,O,E,F,d,g,f,j,N,B,C,K,m]
    ·linarith only[A,J,U,E,R,n,F,d,f,P,B,C,M,V]
    ·linarith only[A,J,O,I,E,F,d,g,f,N,B,C,K,V]
    ·linarith only[A,J,E,n,F,re,f,j,P,B,C,M,x,V]
    ·linarith only[A,J,O,I,F,d,g,f,j,N,B,C,K,V]
    ·linarith only[A,J,O,E,F,d,g,f,j,N,B,C,K,V]
  ·linarith only[A,J,U,E,R,h.pay.floor,um,rb,N,P,az,B,C,S]
  ·linarith only[A,J,U,E,R,F,h.pay.floor,um,rb,N,P,az,B,C]
  ·linarith only[A,J,I,F,D,f,uv,uk,j,kz,YA,B,S]
  ·linarith only[A,J,I,D,f,uv,uk,j,kz,YA,B,C,S]
  ·linarith only[A,J,I,F,D,f,uv,uk,j,kz,YA,B,C]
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
  rcases ucN cost hp with ⟨D,A⟩|⟨D,A,I⟩|⟨D,A,I⟩|⟨D,A⟩
  ·rcases hf with E|E
   ·linarith only[J,B,F,h.q.hK,O,C,h.pay.floor,P,Q,W,N,K,M,A,E]
   ·linarith only[J,B,F,h.b0,h.so,O,C,h.pay.pole.1,Q,R,S,N,K,M,D,A,E]
  ·rcases hf with E|E
   ·linarith only[J,B,F,h.b0,h.so,O,C,P,U,N,K,M,D,I,E]
   ·linarith only[J,B,F,h.b0,h.so,O,C,h.pay.pole.1,Q,R,S,N,K,M,A,I,E]
  ·linarith only[B,F,h.b0,h.so,O,C,V,P,N,K,M,gr,D,A,I]
  ·rcases ubS h.q.hp (by decide) (768) with E|E
   ·linarith only[J,B,F,O,h.pay.floor,V,P,Q,N,K,M,hw,gr,D,A]
   ·linarith only[J,B,F,h.b0,h.so,O,C,P,U,N,K,M,D,A,E]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,P,O,N,A,C,m,V,W,U,S,hk,hL,F,K,E]
    ·linarith only[I,B,D,P,O,N,A,f,n,U,S,hk,hL,F,K,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,P,O,N,A,C,m,V,W,U,S,hk,F,K,Q,E]
    ·linarith only[I,B,D,P,O,N,A,f,n,U,S,hk,F,K,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,P,O,N,A,C,m,V,W,U,S,hk,F,K,Q,E]
    ·linarith only[I,B,D,P,O,N,A,f,n,U,S,hk,F,K,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,h.q.hr,h.q.hK,N,A,C,j,V,W,S,hs,lmu,J,R,E]
    ·linarith only[I,B,D,P,O,N,A,C,f,j,hk,rv,J,F,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,D,P,O,N,A,C,s,m,j,V,W,o,hs,lmu,J,y,F]
   ·linarith only[B,D,P,O,N,A,f,j,o,S,hk,rv,lmu,J,y,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,F,O,YD⟩|⟨E,F,O⟩|⟨E,F,O⟩|⟨E,F⟩|⟨E,F,O,YD⟩|⟨E,F,O⟩|⟨E,F,O,_⟩|⟨E,F⟩
   ·linarith only[C,h.q.hv.2,h.q.ha,m,o,hg,hw,A,E]
   ·linarith only[C,h.q.hv.2,h.q.ha,m,o,hg,hw,A,E]
   ·linarith only[B,C,m,o,J,M,S,av,yn,ya,hg,j,hw,A,E,F,O]
   ·linarith only[B,N,D,P,m,o,J,M,S,av,yn,ya,hg,j,A,E,F]
   ·rcases ubS h.q.hp (by decide) (409) with Q|Q
    ·linarith only[B,C,m,o,J,M,S,av,yn,ya,hg,j,A,E,F,YD,Q]
    ·linarith only[B,D,P,m,o,J,M,n,av,j,A,I,E,F,YD,Q]
   ·rcases ubS h.q.hp (by decide) (358) with Q|Q
    ·rcases step53 i (0) with K|K
     ·linarith only[B,N,C,m,J,M,S,av,yn,ya,hg,A,la,E,O,Q,K]
     ·linarith only[B,N,C,m,J,M,n,av,yn,ya,hg,j,A,la,E,O,K]
    ·rcases h.cash67 with K|⟨K,U⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[B,N,D,P,J,M,n,ay,j,A,I,E,O,Q,K,V]
      ·linarith only[B,N,D,P,m,o,J,M,n,ya,j,A,I,O,Q,K,V]
     ·rcases h.uCases with V|⟨V,YC,YB,YA,YH⟩
      ·linarith only[B,N,D,P,m,o,J,M,j,I,E,O,Q,K,V]
      ·linarith only[B,N,D,P,C,m,o,J,M,uv,hg,A,E,O,K,YB]
   ·rcases h.ubv high with ⟨Q,f⟩|⟨Q,f,l,x⟩|⟨Q,f,l,x⟩|⟨Q,f,l,x,YI⟩|⟨Q,f,l,x,YI⟩
    ·rcases ubS h.q.hp (by decide) (341) with K|K
     ·linarith only[B,C,J,h.pay.floor,av,yn,ya,j,R,s,I,E,F,O,f,K]
     ·rcases h.uCases with V|⟨V,YC,YB,YA,YH⟩
      ·linarith only[B,D,P,J,h.pay.floor,j,A,s,I,E,F,O,f,K,V]
      ·linarith only[B,D,C,J,h.pay.floor,uv,j,A,s,I,E,F,O,f,YB]
    ·rcases ubS h.q.hp (by decide) (341) with K|K
     ·rcases step53 i (0) with V|V
      ·linarith only[B,C,J,n,yn,ya,hg,A,E,F,O,Q,l,x,K,V]
      ·linarith only[B,C,J,n,j,A,R,I,E,F,O,Q,f,x,V]
     ·rcases h.ueM high with ⟨V,YC⟩|V|⟨V,YC,YB,YA⟩|⟨V,YC,YB,YA⟩
      ·linarith only[Q,V]
      ·linarith only[B,D,P,J,n,j,A,I,E,F,O,Q,x,K,V]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YG|YG
       ·linarith only[ay,YC,YG]
       ·rcases step53 p (3389) with YF|YF
        ·linarith only[B,C,J,n,j,A,I,E,F,O,Q,f,K,YA,YF]
        ·linarith only[B,P,J,n,ya,j,A,I,E,F,O,Q,f,K,YG,YF]
      ·linarith only[B,P,J,n,j,A,I,E,F,O,Q,f,l,K,YA]
    ·rcases h.vCases with K|⟨K,U,d,W,YE,YJ⟩
     ·linarith only[B,P,J,n,yn,ya,A,s,I,E,F,O,Q,f,x,K]
     ·linarith only[h.q.he.2,P,R,l,K,U]
    ·linarith only[B,D,C,J,n,j,A,s,I,E,F,O,Q,f,x]
    ·linarith only[B,D,C,J,n,j,A,s,I,E,F,O,Q,f,x]
   ·rcases se I E with ⟨Q,f⟩|Q
    ·simp only at f
     rcases h.ubv high with ⟨K,U⟩|⟨K,U,d,W⟩|⟨K,U,d,W⟩|⟨K,U,d,W,YE⟩|⟨K,U,d,W,YE⟩
     ·linarith only[B,N,D,C,J,h.pay.floor,av,j,A,R,s,I,E,F,U]
     ·linarith only[B,N,D,C,J,n,j,A,R,s,I,E,F,K,W]
     ·linarith only[B,N,P,J,n,j,R,high.w5,s,I,E,F,K,U,W]
     ·linarith only[B,N,D,C,J,n,j,A,s,I,E,F,K,U,W]
     ·linarith only[B,N,D,C,J,n,j,A,s,I,E,F,K,U,W]
    ·rcases h.ubv high with ⟨K,U⟩|⟨K,U,d,W⟩|⟨K,U,d,W⟩|⟨K,U,d,W,YE⟩|⟨K,U,d,W,YE⟩
     ·linarith only[B,N,D,C,J,h.pay.floor,av,j,A,R,s,I,F,Q,U]
     ·linarith only[B,N,D,C,J,n,j,A,R,s,I,F,Q,K,W]
     ·linarith only[B,N,P,J,n,j,R,high.w5,s,I,F,Q,K,U,W]
     ·linarith only[B,N,D,C,J,n,j,A,s,I,F,Q,K,U,W]
     ·linarith only[B,N,D,C,J,n,j,A,s,I,F,Q,K,U,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,D,P,m,o,J,M,S,un,av,A,R,s,I,g,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,D,P,m,o,J,M,S,un,av,cm,A,R,s,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,D,P,m,o,J,M,S,un,av,A,R,s,I,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6061 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F6061 z:=by
 have h:=pay ⟨25529238,25529238,-32126984,7459716,18511766,-25971342,1784587,0,4000000010,66910786,646011,4431917,-17443415,5734731,822004,0,943701⟩ ⟨by decide,by decide,by decide,cast76xa3k0⟩
 dsimp only [F6061,holds,coords,R6061,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa0k0:Rules53 .a 1024 ⟨57448320,52352588,-49621012,19128032,21867681,-40995573,-5093808,0,17690269,55904250,0,0,-18206495,5595546,1096511,0,921371⟩:=by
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
  rcases cost with ⟨B,C,S,K⟩|⟨B,C,S,K,YA⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C,S⟩|⟨B,C⟩
  ·rcases h.ucJ with ⟨M,R⟩|⟨M,R⟩|⟨M,R,U,s⟩|⟨M,R,U,s⟩|⟨M,R,U,s⟩|⟨M,R,U,s⟩|⟨M,R,U,s⟩
   ·rcases ubS h.modT (by decide) (0) with Q|Q
    ·linarith only[A,G,D,E,F,uv,g,P,N,C,K,M,Q]
    ·linarith only[A,D,E,d,F,f,l,P,N,B,C,K]
   ·rcases step53 i (0) with Q|Q
    ·rcases ubS h.q.hp (by decide) (0) with W|W
     ·linarith only[A,J,h.b0,E,F,re,x,P,N,B,C,K,M]
     ·linarith only[A,h.b0,E,d,F,x,j,P,B,C,K,M,W]
    ·rcases step53 k (-1) with W|W
     ·linarith only[A,O,J,d,F,g,j,B,C,K,Q,W]
     ·linarith only[A,h.q.hv.2,J,E,F,x,j,B,C,K,M,Q,W]
   ·linarith only[A,G,D,E,F,x,j,N,B,C,K,M,R,U]
   ·linarith only[A,G,D,E,F,x,j,N,B,C,K,M,R,U]
   ·linarith only[A,G,D,E,F,x,j,N,B,C,K,M,R,U]
   ·linarith only[A,G,D,E,F,x,j,N,B,C,K,M,R,U]
   ·linarith only[A,G,D,E,F,x,j,N,B,C,K,M,R,U]
  ·linarith only[A,D,O,E,f,P,N,m,B,C,K,YA]
  ·rcases h.noGPay with M|⟨M,R⟩|M
   ·linarith only[h.q.he.1,O,h.q.hv.2,h.b0,d,az,hz.hw,B,M]
   ·linarith only[A,I,D,J,E,F,f,l,P,N,B,C]
   ·rcases h.ucJ with ⟨Q,V⟩|⟨Q,V⟩|⟨Q,V,o,n⟩|⟨Q,V,o,n⟩|⟨Q,V,o,n⟩|⟨Q,V,o,n⟩|⟨Q,V,o,n⟩
    ·linarith only[A,I,D,J,E,F,f,l,P,N,B,C]
    ·linarith only[A,I,G,D,E,F,h.limit,f,j,P,B,C,V]
    ·linarith only[A,I,D,O,J,E,F,f,P,N,B,C]
    ·linarith only[A,I,D,O,J,E,F,f,P,N,B,C]
    ·linarith only[A,I,D,O,J,E,F,f,P,N,B,C]
    ·linarith only[A,I,D,O,J,E,F,f,P,N,B,C]
    ·linarith only[A,I,D,O,J,E,F,f,P,N,B,C]
  ·linarith only[A,I,D,J,E,f,l,P,N,B,C,S]
  ·linarith only[A,I,D,J,E,F,f,l,P,N,B,C]
  ·linarith only[A,I,G,D,E,d,F,g,j,m,B,S]
  ·linarith only[A,I,G,D,E,d,g,j,m,B,C,S]
  ·linarith only[A,I,G,D,E,d,F,g,j,m,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F K hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,O,N,U,J,Q,P,V,W,R,S,m,I,j⟩:=h.basics
  have D:=h.q.hi
  have M:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[M,D,h.q.hK,h.bi,h.so,h.cz,J,P,I,F,K,A,E]
   ·linarith only[M,h.q.he.1,D,h.q.hv.1,h.b0,h.so,h.cz,O,Q,I,F,B,A,E]
  ·linarith only[M,D,h.b0,h.so,h.cz,N,J,I,F,K,gr,B,C]
  ·linarith only[D,h.b0,h.cz,N,J,I,F,K,ef,gr,B,A,C]
  ·linarith only[M,D,h.q.hv.2,h.bi,h.cz,J,I,K,hw,gr,her,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,I⟩|⟨D,I,O,N⟩|⟨D,I,O,N⟩|⟨D,I,O⟩
   ·rcases nu with C|C
    ·linarith only[E,A,B,n,P,J,K,S,U,V,Q,hk,hL,D,I,C]
    ·linarith only[E,A,B,P,J,K,W,Q,R,hk,hL,D,I,C]
   ·rcases nu with C|C
    ·linarith only[E,A,B,n,P,J,K,S,U,V,Q,hk,D,I,N,C]
    ·linarith only[E,A,B,P,J,K,W,Q,R,hk,D,I,N,C]
   ·rcases nu with C|C
    ·linarith only[E,A,B,n,P,J,K,S,U,V,Q,hk,D,I,N,C]
    ·linarith only[E,A,B,P,J,K,W,Q,R,hk,D,I,N,C]
   ·rcases nu with C|C
    ·linarith only[E,A,B,h.q.hr,P,J,K,S,f,R,hk,lmu,F,O,C]
    ·linarith only[E,A,B,h.bi,J,K,j,f,hk,rv,F,D,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[A,B,h.q.hr,P,J,K,S,j,U,V,m,hs,lmu,F,y,D]
   ·linarith only[A,B,J,K,j,f,m,R,hk,rv,lmu,F,y,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket n with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,F,K,s⟩|⟨B,F,K⟩|⟨B,F,K⟩|⟨B,F⟩|⟨B,F,K,s⟩|⟨B,F,K⟩|⟨B,F,K,_⟩|⟨B,F⟩
   ·linarith only[J,h.q.hv.2,h.q.ha,R,V,n,hw,A,B]
   ·linarith only[J,h.q.hv.2,h.q.ha,R,V,n,hw,A,B]
   ·linarith only[C,J,R,V,M,o,n,m,hw,A,la,B,F,K]
   ·rcases ubS h.q.hp (by decide) (460) with N|N
    ·linarith only[C,O,J,R,V,M,un,o,n,A,la,B,F,N]
    ·linarith only[C,O,D,E,R,V,M,o,m,A,I,B,F,N]
   ·rcases ubS h.q.hp (by decide) (410) with N|N
    ·linarith only[C,D,E,J,R,V,M,o,n,A,la,B,F,s]
    ·linarith only[C,D,E,R,V,M,um,m,I,B,F,s,N]
   ·rcases h.uCases with N|⟨N,S,f,x,YA⟩
    ·rcases ubS h.q.hp (by decide) (358) with U|U
     ·rcases step53 i (0) with P|P
      ·linarith only[C,O,J,R,M,yn,l,n,A,la,B,K,N,U,P]
      ·linarith only[C,O,J,R,M,yn,l,n,m,A,la,B,K,N,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·linarith only[C,O,D,E,W,M,ay,m,A,I,B,K,N,U,P]
      ·linarith only[C,O,D,E,J,R,V,M,l,n,A,B,K,N,P]
    ·linarith only[C,O,D,E,J,R,V,M,uv,n,A,B,K,f]
   ·rcases h.ubv high with ⟨N,S⟩|⟨N,S,f,x⟩|⟨N,S,f,x⟩|⟨N,S,f,x,YA⟩|⟨N,S,f,x,YA⟩
    ·rcases ubS h.q.hp (by decide) (341) with U|U
     ·linarith only[C,E,W,M,un,o,A,Q,d,I,B,F,K,U]
     ·rcases h.uCases with P|⟨P,YE,YB,YD,YC⟩
      ·linarith only[C,E,W,M,m,Q,high.w5,I,B,F,K,U,P]
      ·linarith only[C,D,E,W,M,uv,A,d,I,B,F,K,P,YB]
    ·rcases ubS h.q.hp (by decide) (341) with U|U
     ·rcases step53 i (0) with P|P
      ·linarith only[C,J,W,M,g,yn,l,n,A,B,F,K,N,f,U,P]
      ·linarith only[C,h.q.he.2,h.q.hv.2,W,M,g,yn,l,A,I,B,F,K,N,S,P]
     ·linarith only[C,E,W,M,g,m,A,I,B,F,K,N,S,f,U]
    ·linarith only[C,E,W,M,g,o,A,Q,d,I,B,F,K,N,S]
    ·linarith only[C,D,E,W,M,g,m,A,d,I,B,F,K,N,S]
    ·linarith only[C,D,E,W,M,g,m,A,d,I,B,F,K,N,S]
   ·rcases se I B with ⟨N,S⟩|N
    ·simp only at S
     linarith only[C,O,D,E,W,M,o,m,A,Q,d,I,B,F]
    ·linarith only[C,O,D,E,W,M,o,m,A,Q,d,I,F,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,D,E,J,R,V,M,o,A,Q,la,I,j,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,D,E,J,R,V,M,o,cm,A,Q,la,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,D,E,R,V,M,o,A,Q,d,la,I,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6070 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F6070 z:=by
 have h:=pay ⟨57448320,52352588,-49621012,19128032,21867681,-40995573,-5093808,0,17690269,55904250,0,0,-18206495,5595546,1096511,0,921371⟩ ⟨by decide,by decide,by decide,cast76xa0k0⟩
 dsimp only [F6070,holds,coords,R6070,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb1019k0:MixRules62 .aux 256 ⟨189092978,159375500,-249999980,63042572,61957543,-124999975,-16276833,0,39310472,170680652,0,29188483,-55415088,13863034,3480432,0,759544⟩ 2310504:=by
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
  rcases cost with ⟨C,D,YD,Q⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by decide) with ⟨x,M,f,m⟩|⟨x,M,f,m,YC⟩
   ·rcases h.vCases with K|⟨K,W,o,g,YF,YE⟩
    ·rcases h.ucJ with ⟨R,O⟩|⟨R,O⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩
     ·linarith only[B,A,h.q.hs,F,G,U,ue,P,C,D,Q,m,K,R]
     ·rcases ubS h.q.hp (by decide) (0) with YB|YB
      ·linarith only[B,A,F,YA,G,re,U,n,P,C,D,Q,m,K]
      ·linarith only[B,N,A,F,YA,G,U,n,C,D,Q,m,K,YB]
     ·linarith only[B,N,A,F,G,U,n,P,C,D,Q,m,K,O,S]
     ·linarith only[B,N,A,F,G,U,n,P,C,D,Q,m,K,O,S]
     ·linarith only[B,N,A,F,G,U,n,P,C,D,Q,m,K,O,S]
     ·linarith only[B,N,A,F,G,U,n,P,C,D,Q,m,K,O,S]
     ·linarith only[B,N,A,F,G,U,n,P,C,D,Q,m,K,O,S]
    ·linarith only[B,A,F,G,J,U,d,V,kz,C,D,Q,m,K]
   ·linarith only[B,A,F,J,U,ue,V,P,kz,C,D,Q,m,YC]
  ·rcases uhz (mix) C (by decide) with ⟨x,M⟩|⟨x,M,f⟩
   ·rcases h.noGPay with K|⟨K,W⟩|K
    ·linarith only[I,h.q.hv.1,h.q.hv.2,h.b0,YA,az,hz.hw,C,K]
    ·linarith only[B,E,I,A,j,F,G,U,V,P,C,D,M,K]
    ·rcases h.ucJ with ⟨R,O⟩|⟨R,O⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩|⟨R,O,S,s⟩
     ·linarith only[B,E,I,A,j,F,G,U,V,P,C,D,M,R]
     ·linarith only[B,E,A,F,G,h.limit,U,n,uv,d,V,C,D,M,O]
     ·linarith only[B,E,I,A,j,F,G,U,n,V,P,C,D,M]
     ·linarith only[B,E,I,A,j,F,G,U,n,V,P,C,D,M]
     ·linarith only[B,E,I,A,j,F,G,U,n,V,P,C,D,M]
     ·linarith only[B,E,I,A,F,G,U,n,ue,V,P,C,D,M]
     ·linarith only[B,E,I,A,j,F,G,U,n,V,P,C,D,M]
   ·linarith only[B,E,I,A,j,F,J,U,V,P,C,D,M,f]
  ·obtain ⟨x,M⟩:=ugc (mix) C (by decide)
   linarith only[B,E,I,A,j,F,G,J,U,V,P,C,D,M]
  ·obtain ⟨x,M⟩:=ugT (mix) C (by decide)
   linarith only[B,E,I,A,j,F,G,J,U,V,P,C,D,M]
  ·rcases uqo (mix) C (by decide) with ⟨x,M,f⟩|⟨x,M,f⟩|⟨x,M⟩
   ·rcases h.ucJ with ⟨K,W⟩|⟨K,W⟩|⟨K,W,o,g⟩|⟨K,W,o,g⟩|⟨K,W,o,g⟩|⟨K,W,o,g⟩|⟨K,W,o,g⟩
    ·linarith only[B,E,A,F,G,uv,uk,d,kz,l,C,D,f,K]
    ·linarith only[B,E,N,A,F,G,U,n,d,kz,l,C,D,f]
    ·linarith only[B,E,A,F,YA,G,U,n,uv,d,C,D,f,W,o]
    ·linarith only[B,E,A,F,YA,G,U,n,uv,d,C,D,f,W,o]
    ·linarith only[B,E,A,F,YA,G,U,n,uv,d,C,D,f,W,o]
    ·linarith only[B,E,A,F,YA,G,U,n,uv,d,C,D,f,W,o]
    ·linarith only[B,E,A,F,YA,G,U,n,uv,d,C,D,f,W,o]
   ·linarith only[B,E,N,A,F,J,n,d,kz,l,C,D,M,f]
   ·linarith only[B,E,N,A,F,G,J,n,d,kz,l,D,x,M]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨K,F⟩|⟨K,F,M⟩
   ·rcases hf with I|I
    ·linarith only[E,D,h.b0,U,S,N,A,W,o,Q,R,P,C,F,I]
    ·linarith only[E,h.q.he.1,J,h.b0,S,N,A,W,f,Q,R,P,B,C,F,I]
   ·rcases hf with I|I
    ·linarith only[E,D,h.b0,U,S,N,A,V,Q,R,P,C,K,M,I]
    ·linarith only[E,h.q.he.1,J,h.b0,S,N,A,W,f,Q,R,P,B,C,M,I]
  ·obtain ⟨K,F,M⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with I|I
   ·linarith only[E,J,D,U,S,N,A,V,Q,R,P,B,C,M,I]
   ·linarith only[E,J,h.b0,S,N,A,W,f,m,n,Q,R,P,B,C,M,I]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨K,F,M⟩|⟨K,F⟩
   ·linarith only[J,D,U,S,N,A,V,Q,P,gr,her,B,O,F,M]
   ·linarith only[E,J,D,U,N,A,V,Q,P,hw,gr,her,O,K,F]
  ·obtain ⟨K,F⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[E,J,D,U,N,A,j,Q,P,hw,gr,her,B,O,F]
  ·obtain ⟨K,F⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[E,J,D,U,N,A,j,Q,P,hw,gr,her,B,C,F]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step V with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 D
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·linarith only[C,B,O,I,F,A,P,f,n,o,V,K,hk,hL,wx0,wx1,wx3,E]
    ·rcases ubS h.q.hp (by decide) (191) with J|J
     ·linarith only[C,h.q.he.2,U,I,F,A,S,V,K,hk,hL,wx0,wx1,wx3,E,J]
     ·rcases step53 k (129) with N|N
      ·linarith only[C,B,O,I,F,P,S,K,hk,hL,D,wx1,wx3,J,N]
      ·linarith only[C,B,x,U,F,A,j,K,hk,hL,D,wx1,wx3,J,N]
   ·rcases nu with E|E
    ·linarith only[C,B,O,I,F,A,P,f,n,o,V,K,hk,wx0,wx1,wx3,wx7,E]
    ·linarith only[C,B,U,I,F,A,P,j,V,K,hk,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[C,B,O,I,F,A,P,f,n,o,V,K,hk,wx0,wx1,wx3,wx7,E]
    ·rcases ubS h.q.hp (by decide) (63) with J|J
     ·linarith only[C,h.q.he.2,U,I,F,A,S,V,K,hk,wx0,wx1,wx3,wx7,E,J]
     ·rcases step53 k (42) with N|N
      ·linarith only[C,h.q.hv.1,O,I,F,P,S,K,hk,D,wx1,wx3,wx7,J,N]
      ·rcases step53 k (44) with W|W
       ·linarith only[C,B,O,I,F,P,S,K,hk,D,wx1,wx3,wx7,J,W]
       ·linarith only[C,B,x,U,F,A,j,K,hk,D,wx1,wx3,wx7,J,W]
   ·rcases nu with E|E
    ·linarith only[C,B,h.q.hr,O,I,F,A,f,d,K,hk,rv,lmu,D,wx2,wx5,E]
    ·linarith only[C,h.q.he.1,B,U,I,F,A,S,g,hk,rv,D,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[B,h.q.hr,O,I,F,A,P,f,m,K,hs,rv,lmu,D,y71,w71,Q]
   ·rcases uca nuq with E|⟨E,s⟩
    ·linarith only[B,x,U,I,F,A,j,m,K,hk,lmu,D,y71,w71,Q,E]
    ·rcases step53 k (0) with J|J
     ·linarith only[h.q.he.1,B,O,I,F,P,S,m,hk,rv,D,y71,w71,Q,E,J]
     ·linarith only[B,U,I,F,A,S,m,K,hk,rv,D,y71,w71,E,s,J]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,s⟩|⟨F,s⟩|⟨F,s⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨C,K,M,YD⟩|⟨C,K,M⟩|⟨C,K,M⟩|⟨C,K⟩|⟨C,K,M,YD⟩|⟨C,K,M⟩|⟨C,K,M,_⟩|⟨C,K⟩
   ·obtain ⟨g,f,P,YF⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[l,h.q.hv.2,h.q.ha,m,W,hg,hw,A,C]
   ·obtain ⟨g,f,P⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[l,h.q.hv.2,h.q.ha,m,W,hg,hw,A,C]
   ·obtain ⟨g,f,P⟩:=uqj (extra) C (by decide)
    linarith only[E,l,m,W,J,B,av,yn,ya,hg,n,hw,A,C,K,M,P]
   ·obtain ⟨g,f⟩:=uqk (extra) C (by decide)
    linarith only[E,I,D,m,W,J,B,o,av,yn,ya,hg,n,A,C,K,f]
   ·obtain ⟨g,f,P,YF⟩:=uql (extra) C (by decide)
    linarith only[E,D,m,W,J,B,o,av,yn,ya,hg,n,A,C,K,YD,YF]
   ·obtain ⟨g,f,P⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (89) with O|O
    ·linarith only[E,I,m,W,J,B,o,av,yn,ya,hg,A,la,C,M,P,O]
    ·rcases h.ueM high with ⟨R,N⟩|R|⟨R,N,j,x⟩|⟨R,N,j,x⟩
     ·linarith only[E,I,D,Q,W,J,uv,av,n,A,F,C,M,P,O,R]
     ·rcases h.vCases with V|⟨V,YR,YQ,YP,YO,YH⟩
      ·linarith only[E,I,S,D,Q,J,B,d,A,F,C,M,P,O,R,V]
      ·linarith only[E,I,D,Q,J,B,n,A,F,C,M,P,O,R,V,YH]
     ·rcases ubS h.q.hp (by decide) (90) with V|V
      ·rcases h.vCases with YA|⟨YA,YG,YN,YM,YL,YK⟩
       ·linarith only[E,I,D,m,W,J,o,d,hg,A,C,M,P,N,V,YA]
       ·linarith only[N,YG]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with YA|YA
       ·linarith only[E,I,D,Q,W,J,o,d,uv,n,F,C,M,P,V]
       ·linarith only[E,I,D,m,W,J,o,d,uv,ya,hg,n,A,C,M,P,YA]
     ·linarith only[E,I,h.q.he.2,D,l,m,W,J,o,d,hg,A,C,M,P,j]
   ·obtain ⟨g,f,P,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with O|⟨O,YC,YU,YT,YS,YI⟩
    ·rcases h.ubv high with ⟨R,N⟩|⟨R,N,j,x⟩|⟨R,N,j,x⟩|⟨R,N,j,x,YE⟩|⟨R,N,j,x,YE⟩
     ·linarith only[E,S,D,Q,J,av,A,U,lm,F,C,K,M,P,O,R]
     ·rcases ubS h.q.hp (by decide) (85) with V|V
      ·linarith only[E,Q,J,o,d,yn,ya,A,lm,F,C,K,M,P,O,j,V]
      ·linarith only[E,S,D,Q,J,o,d,A,F,C,K,M,P,O,N,V]
     ·linarith only[E,D,Q,J,o,d,yn,ya,A,lm,F,C,K,M,P,O,N]
     ·rcases ubS h.q.hp (by decide) (85) with V|V
      ·linarith only[l,h.q.hv.2,hg,n,A,lm,N,V]
      ·linarith only[E,S,D,Q,J,o,d,A,lm,F,C,K,M,P,O,V]
     ·linarith only[E,S,Q,J,o,d,n,A,lm,F,C,K,M,P,O,N]
    ·linarith only[E,D,Q,J,B,n,A,U,F,C,K,M,P,O,YC,YI]
   ·obtain ⟨g,f⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨O,YC⟩|O
    ·simp only at YC
     linarith only[E,I,D,Q,J,B,d,n,A,U,high.w5,lm,F,C,f,YC]
    ·rcases h.ubv high with ⟨R,N⟩|⟨R,N,j,x⟩|⟨R,N,j,x⟩|⟨R,N,j,x,YE⟩|⟨R,N,j,x,YE⟩
     ·linarith only[E,I,D,Q,J,uv,av,n,A,U,lm,F,K,f,O,R]
     ·linarith only[E,I,S,D,Q,J,o,d,n,A,U,F,K,f,O,N]
     ·linarith only[E,I,D,Q,J,o,d,n,U,high.w5,F,K,f,O,N]
     ·linarith only[E,I,D,Q,J,o,d,n,A,lm,F,K,f,O,N,j]
     ·linarith only[E,I,D,Q,J,o,d,n,A,lm,F,K,f,O,N,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb2 F with YB|⟨YB,YJ⟩|YB
   ·linarith only[I,S,D,m,W,J,B,o,av,n,A,F,s,y,y2,YB]
   ·linarith only[D,m,W,J,B,o,av,yn,ya,n,A,F,s,y,y2,YB,YJ]
   ·linarith only[I,D,Q,J,B,d,n,A,U,high.w5,lm,F,s,y,y2,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[I,S,D,m,W,J,B,o,av,cm,n,A,U,F,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[I,D,m,W,J,B,o,av,yn,ya,n,A,U,F,s,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6082 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F6082 z:=by
 have h:=pay ⟨189092978,159375500,-249999980,63042572,61957543,-124999975,-16276833,0,39310472,170680652,0,29188483,-55415088,13863034,3480432,0,759544⟩ (2310504) ⟨by decide,by decide,by decide,cast76xb1019k0⟩
 dsimp only [F6082,holds,coords,R6082,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z295k1:JRulesB72 .z .psi 256 ⟨4000000500,4000000500,-3999999980,3128389625,4000000070,-3999999975,-318103313,0,2791462475,4000000010,0,1840948348,-3836561264,0,574197660,50932651,26508608⟩ 0 0:=by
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
  rcases cost with ⟨D,E,S,R⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩
  ·rcases uqn (mix) D (by decide) with ⟨P,O,W,l⟩|⟨P,O,W,l,YB⟩
   ·rcases ubS h.q.hp (by decide) (2) with M|M
    ·rcases h.neg hz with V|⟨V,YA⟩
     ·rcases ubS h.q.hp (by decide) (0) with s|s
      ·linarith only[A,F,C,J,h.q.hK,B,re,N,Q,E,S,R,V]
      ·linarith only[A,F,G,n,C,m,j,o,x,D,E,S,R,s]
     ·linarith only[A,F,C,B,un,f,ue,N,U,E,S,R,V]
    ·linarith only[A,F,G,n,C,m,j,um,o,D,E,S,R,M]
   ·linarith only[A,F,C,J,m,j,B,un,N,U,D,E,S,R]
  ·rcases uhz (mix) D (by decide) with ⟨P,O⟩|⟨P,O,W⟩
   ·rcases h.noGPay with M|⟨M,g⟩|M
    ·linarith only[A,G,C,h.q.hv.2,m,j,az,hz.hw,D,M]
    ·linarith only[A,F,I,K,G,C,J,f,N,Q,D,E,M]
    ·rcases step53 p (1285) with V|V
     ·linarith only[A,F,I,K,G,C,J,B,f,N,Q,D,E]
     ·linarith only[A,F,I,K,G,C,J,B,f,N,Q,D,E]
   ·rcases h.noGPay with M|⟨M,g⟩|M
    ·linarith only[A,G,C,h.q.hv.2,m,j,az,hz.hw,D,M]
    ·linarith only[A,F,I,K,G,C,J,f,N,Q,D,E,M]
    ·linarith only[A,F,I,K,G,C,J,B,f,N,Q,D,E]
  ·obtain ⟨P,O⟩:=ugc (mix) D (by decide)
   linarith only[A,F,I,K,G,C,J,B,f,N,Q,D,E]
  ·obtain ⟨P,O⟩:=ugT (mix) D (by decide)
   linarith only[A,F,I,K,G,C,J,B,f,N,Q,D,E]
  ·rcases uqo (mix) D (by decide) with ⟨P,O,W⟩|⟨P,O,W⟩|⟨P,O⟩
   ·linarith only[A,F,I,n,m,j,B,o,x,d,U,D,E,O]
   ·linarith only[A,F,I,K,n,m,j,B,o,x,d,U,D,E]
   ·linarith only[A,F,I,K,n,m,j,B,o,x,d,U,E,P]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨F,K⟩|⟨F,K,U⟩
   ·rcases hf with P|P
    ·linarith only[A,J,D,I,h.q.hv.2,h.b0,h.so,E,N,n,O,R,Q,C,P]
    ·linarith only[A,J,D,h.q.he.2,V,h.b0,h.so,N,o,f,j,O,R,Q,B,C,P]
   ·linarith only[A,J,D,W,I,V,h.b0,h.so,N,S,O,R,gr,C,F]
  ·obtain ⟨F,K,U⟩:=uet (ucN mix hp) B (by decide)
   linarith only[A,J,D,W,I,V,h.b0,h.so,N,S,O,R,gr,B,C]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨F,K,U⟩|⟨F,K⟩
   ·linarith only[A,D,W,I,h.b0,m,N,O,R,Q,ef,gr,B,M,K]
   ·linarith only[A,J,D,I,E,N,S,O,Q,hw,gr,her,M,F]
  ·obtain ⟨F,K⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,J,D,I,E,N,S,O,Q,hw,gr,her,B,M]
  ·obtain ⟨F,K⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,J,D,I,E,N,S,O,Q,hw,gr,her,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev N K hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,m,S,I,f,Q,V,j,n,O,P,s,U,o⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have E:=h.q.he.2
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step N with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 D
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl D).1 hL
    rcases nu with C|C
    ·linarith only[A,F,E,B,I,Q,O,P,N,K,hk,hs,hX,wx0,wx1,lh,C]
    ·linarith only[A,F,E,B,S,I,N,K,hk,hs,hX,wx0,wx1,lh,C]
   ·rcases nu with C|C
    ·linarith only[A,F,E,B,I,Q,O,P,N,K,hk,hs,wx0,wx1,wx2,wx3,C]
    ·linarith only[A,F,E,B,S,I,N,K,hk,hs,wx0,wx1,wx2,wx3,C]
   ·rcases nu with C|C
    ·linarith only[A,F,E,B,I,Q,O,P,N,K,hk,hs,wx0,wx1,wx2,wx3,C]
    ·linarith only[A,F,E,B,S,I,N,K,hk,hs,wx0,wx1,wx2,wx3,C]
   ·have lz:=(logs rfl D).2 wx0
    linarith only[A,F,h.q.he.1,h.q.hi,h.q.hr,h.q.hK,I,V,hs,rv,D,wx1,wx2,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with J|J
   ·rcases ubS h.q.hp (by decide) (445) with C|C
    ·linarith only[A,B,h.q.hv.2,W,I,Q,O,P,U,K,hk,hs,lmu,xmu,D,y71,J]
    ·linarith only[A,h.q.he.1,h.q.hi,B,I,Q,O,P,U,hk,hs,hL,hX,lmu,y71,J,C]
   ·linarith only[A,h.q.hr,h.q.hK,W,I,V,U,K,hs,rv,lmu,xmu,D,y71,J]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,J,K,YB⟩|⟨C,J,K⟩|⟨C,J,K⟩|⟨C,J⟩|⟨C,J,K,YB⟩|⟨C,J,K⟩|⟨C,J,K,_⟩|⟨C,J⟩
   ·have lz:=(logs rfl E).1 J
    obtain ⟨m,j,s,YJ⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,D,YA,h.q.ha,R,l,g,hw,B,C]
   ·obtain ⟨m,j,s⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,D,YA,h.q.ha,R,l,g,hw,B,C]
   ·have lz:=(logs rfl E).1 J
    obtain ⟨m,j,s⟩:=uqj (extra) C (by decide)
    linarith only[A,I,M,Q,D,R,o,f,yn,ya,g,V,B,la,C,K,lz]
   ·obtain ⟨m,j⟩:=uqk (extra) C (by decide)
    linarith only[A,I,N,M,Q,D,R,o,f,yn,ya,g,V,B,la,C,J]
   ·have lz:=(logs rfl E).1 J
    obtain ⟨m,j,s,YJ⟩:=uql (extra) C (by decide)
    linarith only[A,I,Q,D,R,o,f,yn,ya,g,V,B,la,C,K,YB,lz]
   ·obtain ⟨m,j,s⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (89) with P|P
    ·linarith only[A,I,N,Q,D,R,F,o,f,g,V,B,la,C,J,K]
    ·rcases h.ueM high with ⟨W,YC⟩|W|⟨W,YC,YG,YH⟩|⟨W,YC,YG,YH⟩
     ·linarith only[A,I,N,h.q.he.1,D,R,l,f,V,B,E,C,J,K,P,W]
     ·rcases step53 e (0) with YF|YF
      ·linarith only[A,I,N,O,D,o,f,V,B,E,C,J,K,P,W]
      ·linarith only[A,I,N,O,YA,F,f,B,E,C,J,K,P,W,YF]
     ·linarith only[A,I,N,D,R,l,o,g,V,B,C,J,K,P,W,YC]
     ·linarith only[A,I,N,Q,O,D,R,l,o,g,B,C,J,K,W,YG]
   ·have lz:=(logs rfl E).1 J
    obtain ⟨m,j,s,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨P,U⟩|⟨P,U,YE,YD⟩|⟨P,U,YE,YD⟩|⟨P,U,YE,YD,YI⟩|⟨P,U,YE,YD,YI⟩
    ·linarith only[A,I,M,O,un,f,V,B,S,d,E,C,K,lz,P]
    ·linarith only[A,I,M,h.q.he.1,D,o,yn,ya,B,S,d,E,C,K,lz,P]
    ·linarith only[A,I,M,O,un,o,f,B,S,d,E,C,K,lz,U]
    ·linarith only[A,I,M,O,D,o,V,B,d,E,C,K,lz,P,U]
    ·linarith only[A,I,M,O,D,o,V,B,d,E,C,K,lz,P,U]
   ·obtain ⟨m,j⟩:=ued (extra) C (by decide)
    rcases se E C with ⟨P,U⟩|P
    ·simp only at U
     linarith only[A,I,N,M,O,F,un,f,V,B,S,d,E,C,U]
    ·linarith only[A,I,N,M,O,F,un,f,V,B,S,d,E,J,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,N,M,Q,D,R,l,o,f,yn,ya,V,B,d,E,n,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 E with x|⟨x,YL,YK⟩|x
   ·linarith only[A,N,M,Q,D,R,F,o,f,cm,V,B,la,E,y,x]
   ·linarith only[A,O,R,l,F,un,f,cm,V,B,d,E,y,x,YL,YK]
   ·linarith only[A,N,M,O,F,un,f,cm,V,B,S,d,E,y,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,N,M,D,YA,R,l,F,f,yn,ya,V,B,S,E,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6096 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6096 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,3128389625,4000000070,-3999999975,-318103313,0,2791462475,4000000010,0,1840948348,-3836561264,0,574197660,50932651,26508608⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z295k1⟩
 dsimp only [F6096,holds,coords,R6096,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76t225k0:uAos .skip 128 ⟨14761007,14761007,-12390501,3833814,5700791,-9534465,-2560185,0,3806716,30561933,119381,2011120,-3120853,834888,467162,0,0⟩ 0 417442:=by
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
  rcases cost with ⟨A,F,YB,YA⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩
  ·have O:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.vCases with P|⟨P,l,g,d,x,n⟩
   ·rcases h.ucJ with ⟨K,J⟩|⟨K,J⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩|⟨K,J,N,Q⟩
    ·linarith only[C,G,B,h.q.hs,E,D,S,ue,M,A,F,O,K]
    ·rcases ubS h.q.hp (by decide) (0) with m|m
     ·linarith only[C,G,B,h.b0,h.so,E,D,re,S,R,M,A,F,O]
     ·linarith only[C,I,G,h.b0,h.so,E,D,S,R,A,F,O,P,m]
    ·linarith only[C,I,G,B,E,D,S,R,M,A,F,O,J,N]
    ·linarith only[C,I,G,B,E,D,S,R,M,A,F,O,J,N]
    ·linarith only[C,I,G,B,E,D,S,R,M,A,F,O,J,N]
    ·linarith only[C,I,G,B,E,S,R,M,A,F,O,J,N,Q]
    ·linarith only[C,I,G,B,E,S,R,M,A,F,O,J,N,Q]
   ·linarith only[C,G,E,D,V,S,f,U,kz,A,F,O,P]
  ·have O:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,W,h.q.he.1,B,E,R,o,s,f,U,M,A,O]
  ·have O:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,W,h.q.he.1,B,E,R,o,s,f,U,M,A,O]
  ·have O:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,W,h.q.he.1,B,E,R,o,s,f,U,M,A,O]
  ·have O:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.vCases with P|⟨P,l,g,d,x,n⟩
   ·rcases ubS h.q.hp (by decide) (15) with K|K
    ·linarith only[B,f,j,A,K]
    ·linarith only[C,W,I,G,h.b0,h.so,E,D,V,R,A,O,P,K]
   ·linarith only[C,W,G,E,D,V,f,kz,j,A,O,P,n]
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
  have J:-256≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨B,D⟩|⟨B,D⟩|⟨B,D,O⟩|⟨B,D,O⟩|⟨B,D⟩
  ·linarith only[F,C,E,h.b0,h.so,h.cz,P,A,K,N,I,M,gr,B,J]
  ·linarith only[F,C,E,h.b0,h.so,h.cz,P,A,K,N,I,M,gr,B,J]
  ·linarith only[F,C,E,h.b0,h.cz,P,A,K,N,I,M,ef,gr,B,J]
  ·linarith only[F,C,E,h.cz,A,h.pay.floor,K,Q,N,I,M,hw,gr,B,J]
  ·linarith only[F,C,E,h.cz,A,h.pay.floor,K,Q,N,I,M,hw,gr,B,J]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 J
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨E,N⟩,O⟩|⟨⟨E,N,U,o⟩,O⟩|⟨⟨E,N,U,o⟩,O⟩|⟨⟨E,N,U⟩,O⟩
   ·rcases nu with I|I
    ·linarith only[K,C,F,x,R,P,Q,B,A,n,V,W,S,hs,hL,E,O,I]
    ·linarith only[K,C,F,R,P,Q,B,A,j,S,f,hs,hL,E,O,I]
   ·rcases nu with I|I
    ·linarith only[K,C,F,x,R,P,Q,B,A,n,V,W,S,hs,E,N,O,I]
    ·linarith only[K,C,F,R,P,Q,B,A,j,S,f,hs,E,N,O,I]
   ·rcases nu with I|I
    ·linarith only[K,C,F,x,R,P,Q,B,A,n,V,W,S,hs,E,N,O,I]
    ·linarith only[K,C,F,R,P,Q,B,A,j,S,f,hs,E,N,O,I]
   ·linarith only[K,C,F,h.q.hs,R,P,Q,B,A,m,hs,rv,J,E,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=rest3 (by omega)
   norm_num[urn,urj] at O
   rcases nu with E|E
   ·linarith only[C,F,h.q.hr,R,P,Q,B,A,m,V,W,s,f,hs,lmu,J,O,E]
   ·linarith only[C,F,h.q.hs,R,P,Q,B,A,m,s,hs,rv,lmu,J,O,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,n⟩|⟨J,n⟩|⟨J,n⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm J
   simp only[Main,urn,urj] at jm
   rcases one with ⟨C,K,j,YE⟩|⟨C,K,j⟩|⟨C,K,j⟩|⟨C,K⟩|⟨C,K,j,YE⟩|⟨C,K,j⟩|⟨C,K,j,_⟩|⟨C,K⟩
   ·have P:-256≤yJ:=by clear * - jm C;omega
    linarith only[R,h.q.hv.2,h.q.ha,S,V,hg,hw,B,C]
   ·have P:-256≤yJ:=by clear * - jm C;omega
    linarith only[R,h.q.hv.2,h.q.ha,S,V,hg,hw,B,C]
   ·have P:-256≤yJ:=by clear * - jm C;omega
    linarith only[F,R,S,V,M,D,A,l,hg,o,hw,B,la,C,K,P]
   ·have P:-256≤yJ:=by clear * - jm C;omega
    rcases h.vCases with N|⟨N,x,YL,YK,YJ,YC⟩
    ·linarith only[F,O,E,I,R,S,V,M,D,A,d,hg,B,la,C,P]
    ·linarith only[F,O,I,S,V,M,D,A,hg,o,B,C,P,N,x,YC]
   ·have P:-128≤yJ:=by clear * - jm C;omega
    rcases ubS h.q.hp (by decide) (51) with N|N
    ·linarith only[F,R,S,M,D,A,l,yn,ya,hg,o,B,la,C,K,P,N]
    ·rcases h.vCases with U|⟨U,s,YI,YH,YG,YB⟩
     ·linarith only[F,E,I,S,V,M,D,A,d,J,C,K,P,N,U]
     ·linarith only[F,I,M,A,h.pay.floor,o,B,J,C,K,P,N,U,s,YB]
   ·have P:128≤yJ:=by clear * - jm C;omega
    rcases ubS h.q.hp (by decide) (44) with N|N
    ·linarith only[F,O,R,S,M,D,A,l,yn,ya,hg,o,B,la,C,P,N]
    ·rcases h.vCases with U|⟨U,s,YI,YH,YG,YB⟩
     ·rcases h.cash67 with f|⟨f,W⟩
      ·linarith only[F,O,E,I,S,V,M,D,un,d,J,C,P,N,U]
      ·linarith only[F,O,E,I,S,V,M,D,l,B,J,C,P,N,U,f]
     ·linarith only[F,O,I,M,D,A,o,B,J,C,P,N,U,s,YB]
   ·have P:-256≤yJ:=by clear * - jm C;omega
    rcases h.vCases with N|⟨N,x,YL,YK,YJ,YC⟩
    ·rcases h.cash67 with U|⟨U,s⟩
     ·rcases h.ubv high with ⟨f,W⟩|⟨f,W,YA,m⟩|⟨f,W,YA,m⟩|⟨f,W,YA,m,YF⟩|⟨f,W,YA,m,YF⟩
      ·linarith only[U,f]
      ·linarith only[F,E,I,R,M,un,d,B,Q,J,C,K,P,W,m]
      ·linarith only[F,I,M,un,d,yn,ya,B,g,J,C,K,P,N,W,m]
      ·linarith only[F,E,M,un,d,o,B,g,J,C,K,P,N,W,m]
      ·linarith only[F,E,M,un,d,o,B,g,J,C,K,P,N,W,m]
     ·linarith only[F,E,I,M,l,B,Q,g,J,C,K,P,N,U,s]
    ·linarith only[F,I,M,A,h.pay.floor,o,B,Q,J,C,K,P,N,x,YC]
   ·have P:-256≤yJ:=by clear * - jm C;omega
    rcases se J C with ⟨N,x⟩|N
    ·simp only at x
     linarith only[F,O,E,I,M,A,h.pay.floor,d,o,B,Q,g,J,C,P]
    ·linarith only[F,O,E,I,M,A,h.pay.floor,d,o,B,Q,g,J,N,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have P:=jr (by omega)
   norm_num[urn,urj] at P
   linarith only[O,E,I,S,V,M,D,A,l,B,Q,g,la,J,n,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have P:=jr (by omega)
   norm_num[urn,urj] at P
   linarith only[O,E,I,S,V,M,D,A,l,cm,B,Q,g,la,J,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have P:=jr (by omega)
   norm_num[urn,urj] at P
   rcases ubV hb0 (by decide) (26) with YD|YD
   ·linarith only[O,E,I,S,V,M,D,A,l,yn,ya,B,Q,g,n,P,YD]
   ·linarith only[O,E,I,S,V,M,D,A,d,l,cm,B,Q,g,P,YD]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6102 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 128 d C E → 0≤T0 128 z d+C*z.mix+E*J):F6102 z:=by
 have h:=pay ⟨14761007,14761007,-12390501,3833814,5700791,-9534465,-2560185,0,3806716,30561933,119381,2011120,-3120853,834888,467162,0,0⟩ (0) (417442) ⟨by decide,by decide,by decide,jet76t225k0⟩
 dsimp only [F6102,holds,coords,R6102,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (417442:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76e357k0:JRulesB72 .e .psi 512 ⟨30078957,23233379,-29860159,4467441,19502388,-23969689,-3706690,0,4000000010,52622873,603516,4014350,-10761298,1002818,1043838,0,532311⟩ 73559 338475:=by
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
  rcases cost with ⟨D,F,YL,d⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·have f:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YD,P,YE,l⟩|⟨YD,P,YE,l,YK⟩
   ·rcases h.ucJ with ⟨S,x⟩|⟨S,x⟩|⟨S,x,YC,YG⟩|⟨S,x,YC,YG⟩|⟨S,x,YC,YG⟩|⟨S,x,YC,YG⟩|⟨S,x,YC,YG⟩
    ·rcases ubS h.modT (by decide) (0) with O|O
     ·linarith only[A,C,U,W,B,I,G,V,uk,j,Q,F,d,l,f,S,O]
     ·linarith only[A,C,W,B,I,YJ,G,V,un,j,Q,D,F,d,l,f,O]
    ·rcases ubS h.q.hp (by decide) (0) with O|O
     ·rcases h.neg hz with M|⟨M,g⟩
      ·linarith only[A,C,h.q.hK,h.b0,I,G,V,re,un,n,j,Q,D,F,d,l,f]
      ·linarith only[A,C,W,I,G,V,re,un,n,j,YH,D,F,d,l,f,M]
     ·linarith only[A,C,W,I,YJ,G,V,un,n,uv,s,Q,F,d,l,f,O]
    ·linarith only[A,C,U,W,I,G,V,n,s,Q,D,F,d,l,f,S,x,YC]
    ·linarith only[A,C,U,W,I,G,V,n,s,Q,D,F,d,l,f,S,x,YC]
    ·linarith only[A,C,U,W,I,G,V,n,s,Q,D,F,d,l,f,S,x,YC]
    ·rcases ubS h.q.hp (by decide) (0) with O|O
     ·linarith only[A,U,D,x,YC,O]
     ·linarith only[A,C,K,N,I,YJ,G,n,Q,D,F,d,l,f,S,x,YG,O]
    ·linarith only[A,C,B,I,YJ,G,n,s,Q,D,F,d,l,f,S,x,YC,YG]
   ·linarith only[A,C,W,B,I,YJ,V,h.pay.pole.1,re,j,Q,D,F,d,l,YK,f]
  ·have f:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YD,P⟩|⟨YD,P,YE⟩
   ·rcases h.noGPay with S|⟨S,x⟩|S
    ·linarith only[A,K,B,N,h.b0,YJ,az,hz.hw,D,S]
    ·rcases h.cash67 with O|⟨O,m⟩
     ·linarith only[A,S,O]
     ·linarith only[A,C,E,W,B,I,G,re,ur,Q,az,hz.hw,D,F,P,f,S,m]
    ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩
     ·linarith only[A,C,E,B,N,I,G,un,s,j,az,hz.hw,D,F,P,f,S,m]
     ·linarith only[A,C,E,U,B,I,G,J,un,n,s,j,D,F,P,f,S,m]
     ·rcases h.zero67 with M|M|M|⟨M,g⟩|M|M|M
      ·linarith only[A,O,M]
      ·linarith only[A,m,M]
      ·linarith only[A,C,E,I,G,J,n,s,j,Q,hz.hw,D,F,P,f,O,o,M]
      ·linarith only[A,C,E,B,N,R,I,G,J,n,j,Q,D,F,P,f,O,g]
      ·linarith only[A,C,E,K,B,N,R,I,G,n,Q,D,F,P,f,O,o,M]
      ·linarith only[A,C,E,K,B,N,R,I,G,J,n,Q,D,F,P,f,O,M]
      ·linarith only[A,C,E,K,B,R,I,G,J,n,s,Q,D,F,P,f,O,M]
     ·rcases h.zero67 with M|M|M|⟨M,g⟩|M|M|M
      ·linarith only[A,O,M]
      ·linarith only[A,m,M]
      ·linarith only[A,C,E,K,R,I,G,J,n,s,Q,D,F,P,f,O,o,M]
      ·linarith only[A,C,E,B,I,G,J,un,n,s,j,Q,D,F,P,f,o,g]
      ·linarith only[A,C,E,B,N,R,I,G,re,n,Q,D,F,P,f,O,o,M]
      ·rcases step53 p (2518) with YF|YF
       ·linarith only[A,C,E,K,B,I,G,J,un,n,s,j,Q,D,F,P,f,M]
       ·linarith only[A,C,E,W,B,R,I,G,un,n,j,Q,D,F,P,f,YF]
      ·linarith only[A,C,E,K,B,R,I,G,J,n,s,Q,D,F,P,f,O,M]
     ·linarith only[A,C,E,K,B,R,I,G,n,s,Q,D,F,P,f,O,YA,o]
     ·rcases h.zero67 with M|M|M|⟨M,g⟩|M|M|M
      ·linarith only[A,O,M]
      ·linarith only[A,m,M]
      ·linarith only[A,C,E,K,B,R,I,G,J,n,s,Q,D,F,P,f,O,M]
      ·linarith only[A,C,E,B,N,R,I,G,J,un,n,j,Q,D,F,P,f,M]
      ·linarith only[A,C,E,K,B,N,R,I,G,n,Q,D,F,P,f,O,o,M]
      ·rcases ubS h.q.hp (by decide) (0) with YF|YF
       ·linarith only[A,C,E,B,N,R,I,G,J,n,Q,D,F,P,f,O,M,YF]
       ·linarith only[A,C,E,K,B,N,I,G,J,n,Q,D,F,P,f,O,M,YF]
      ·linarith only[A,C,E,K,B,R,I,G,J,n,s,Q,D,F,P,f,O,M]
     ·rcases h.zero67 with M|M|M|⟨M,g⟩|M|M|M
      ·linarith only[A,O,M]
      ·linarith only[A,m,M]
      ·linarith only[A,C,E,K,B,I,G,J,n,s,j,Q,D,F,P,f,O,M]
      ·linarith only[A,C,E,K,B,N,I,G,J,un,n,j,Q,D,F,P,f,g]
      ·linarith only[A,C,E,K,B,N,R,I,G,n,Q,D,F,P,f,O,o,M]
      ·linarith only[A,C,E,K,B,I,G,J,un,n,s,j,Q,D,F,P,f,M]
      ·linarith only[A,C,E,K,B,R,I,G,J,n,s,Q,D,F,P,f,O,M]
   ·linarith only[A,C,E,B,N,I,h.pay.floor,um,rb,s,j,az,hz.hw,D,F,P,YE,f]
  ·have f:-2048≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with S|⟨S,x⟩|S
   ·linarith only[A,K,B,N,h.b0,YJ,az,hz.hw,D,S]
   ·linarith only[A,C,E,N,I,G,h.pay.floor,re,av,s,j,Q,hz.hw,D,F,P,f,x]
   ·rcases h.cash67 with O|⟨O,m⟩
    ·rcases h.ucJ with ⟨M,g⟩|⟨M,g⟩|⟨M,g,YI,YB⟩|⟨M,g,YI,YB⟩|⟨M,g,YI,YB⟩|⟨M,g,YI,YB⟩|⟨M,g,YI,YB⟩
     ·linarith only[A,O,M]
     ·linarith only[A,C,E,U,B,I,G,J,un,n,s,j,D,F,P,f,S,g]
     ·linarith only[A,C,E,K,B,N,R,I,G,J,n,Q,D,F,P,f,O,YB]
     ·linarith only[A,C,E,U,B,I,G,J,un,n,s,j,Q,D,F,P,f,YB]
     ·linarith only[A,C,E,K,B,R,I,G,n,s,Q,D,F,P,f,O,YI,YB]
     ·linarith only[A,C,E,U,W,I,G,J,un,n,s,j,D,F,P,f,S,YB]
     ·linarith only[A,C,E,U,W,I,G,J,un,n,s,j,D,F,P,f,S,YB]
    ·linarith only[A,C,E,W,B,I,G,re,ur,Q,az,hz.hw,D,F,P,f,O,m]
  ·have f:-2048≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,P⟩:=ugT (mix) D (by decide)
   rcases h.noGPay with S|⟨S,x⟩|S
   ·linarith only[A,K,B,N,h.b0,YJ,az,hz.hw,D,S]
   ·linarith only[A,C,E,N,I,G,h.pay.floor,re,av,s,j,Q,hz.hw,D,F,P,f,x]
   ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩|⟨O,m,YA,o⟩
    ·linarith only[A,C,E,B,N,I,G,un,s,j,az,hz.hw,D,F,P,f,S,m]
    ·linarith only[A,C,E,U,B,I,G,J,un,n,s,j,D,F,P,f,S,m]
    ·linarith only[A,C,E,K,B,N,R,I,G,J,n,Q,D,F,P,f,O,o]
    ·linarith only[A,C,E,U,B,I,G,J,un,n,s,j,Q,D,F,P,f,o]
    ·linarith only[A,C,E,K,B,R,I,G,n,s,Q,D,F,P,f,O,YA,o]
    ·linarith only[A,C,E,U,W,I,G,J,un,n,s,j,D,F,P,f,S,o]
    ·linarith only[A,C,E,U,W,I,G,J,un,n,s,j,D,F,P,f,S,o]
  ·have f:-2048≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YD,P,YE⟩|⟨YD,P,YE⟩|⟨YD,P⟩
   ·linarith only[A,C,E,W,I,G,V,n,uv,uk,s,kz,YH,D,F,YE,f]
   ·linarith only[A,C,E,W,I,V,n,uv,uk,s,kz,YH,D,F,P,YE,f]
   ·rcases ubS h.q.hp (by decide) (127) with S|S
    ·linarith only[A,B,s,YH,YD,S]
    ·linarith only[A,C,E,W,I,G,V,n,uv,uk,s,kz,YH,F,P,f,S]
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
  have V:-2048≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,E⟩|⟨C,E⟩|⟨C,E,R⟩|⟨C,E,R⟩|⟨C,E⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨Q,M⟩|⟨Q,M,P⟩
   ·rcases hf with K|K
    ·rcases ubV hb0 (by decide) (-49) with f|f
     ·linarith only[A,I,U,h.q.hv.2,O,N,h.pay.floor,l,uk,x,d,W,S,j,lf,E,M,V,K,f]
     ·linarith only[A,I,B,F,O,N,J,h.pay.floor,l,n,uk,W,S,j,E,M,V,K,f]
    ·linarith only[A,I,B,F,U,O,m,N,D,J,n,x,d,W,S,C,E,M,V,K]
   ·rcases hf with K|K
    ·linarith only[A,I,B,F,O,m,N,D,g,o,W,S,j,E,Q,P,V,K]
    ·linarith only[A,I,B,F,U,O,m,N,D,J,n,x,d,W,S,C,E,P,V,K]
  ·obtain ⟨Q,M,P⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,I,B,F,O,m,N,D,o,uv,W,S,j,C,E,P,V,K]
   ·rcases h.far1 S more C with f|f
    ·rcases ubS h.q.hp (by decide) (281) with s|s
     ·linarith only[A,I,U,h.b0,m,N,D,J,n,x,d,W,S,j,C,E,P,V,K,s]
     ·linarith only[A,I,B,F,O,m,N,D,o,n,W,S,j,C,E,P,V,K,s]
    ·linarith only[A,I,B,F,U,O,m,N,D,J,n,x,d,W,C,E,P,V,K,f]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨Q,M,P⟩|⟨Q,M⟩
   ·rcases hf with K|K
    ·linarith only[A,B,F,O,m,N,D,g,o,W,S,j,C,R,M,P,V,K]
    ·linarith only[A,B,F,O,m,N,D,J,l,n,W,S,j,gr,R,M,P,V,K]
   ·linarith only[A,I,B,F,O,N,h.pay.floor,g,o,n,W,S,j,hw,gr,R,Q,M,V]
  ·obtain ⟨Q,M⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,B,F,O,N,h.pay.floor,g,o,n,W,S,j,hw,gr,C,R,M,V]
  ·obtain ⟨Q,M⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,B,F,O,N,h.pay.floor,g,o,n,W,S,j,hw,gr,C,E,M,V]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step U with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 K
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 K
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with I|I
    ·linarith only[A,J,C,F,P,Q,S,N,B,E,m,n,o,U,hs,hL,wx0,wx1,wx3,O,I]
    ·linarith only[A,J,C,F,Q,S,N,B,f,s,U,j,hs,hL,wx0,wx1,wx3,O,I]
   ·rcases nu with I|I
    ·linarith only[A,J,C,F,P,Q,S,N,B,E,m,n,o,U,hs,wx0,wx1,wx3,wx7,O,I]
    ·linarith only[A,J,C,F,Q,S,N,B,f,s,U,j,hs,wx0,wx1,wx3,wx7,O,I]
   ·rcases nu with I|I
    ·linarith only[A,J,C,F,P,Q,S,N,B,E,m,n,o,U,hs,wx0,wx1,wx3,wx7,O,I]
    ·rcases step53 k (85) with V|V
     ·linarith only[A,J,P,h.b0,S,N,B,l,f,U,j,hk,wx0,wx1,wx3,wx7,O,I,V]
     ·linarith only[A,J,C,F,Q,N,B,f,s,U,j,hk,wx0,wx1,wx3,wx7,O,I,V]
   ·rcases nu with I|I
    ·linarith only[A,J,C,F,h.q.hs,Q,N,B,E,m,uk,x,hs,rv,lmu,K,wx2,wx5,O,I]
    ·linarith only[A,J,C,F,Q,S,N,B,E,g,x,hs,rv,K,wx0,wx2,wx5,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with W|W
   ·linarith only[A,C,F,P,Q,S,N,B,E,m,n,o,d,hs,hL,lmu,K,y71,w71,O,W]
   ·linarith only[A,C,F,Q,S,N,B,f,x,d,j,hs,rv,lmu,K,y71,w71,O,W]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YI⟩|⟨I,YI⟩|⟨I,YI⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,N,S,YA⟩|⟨D,N,S⟩|⟨D,N,S⟩|⟨D,N⟩|⟨D,N,S,YA⟩|⟨D,N,S⟩|⟨D,N,S,_⟩|⟨D,N⟩
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YH,o,m,YG⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,F,h.q.hv.2,h.q.ha,YD,l,hg,hw,B,D]
   ·have f:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YH,o,m⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,F,h.q.hv.2,h.q.ha,YD,l,hg,hw,B,D]
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YH,o,m⟩:=uqj (extra) D (by decide)
    linarith only[A,C,F,YD,l,K,J,g,av,hg,s,hw,B,la,D,N,S,m,f]
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YH,o⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (230) with R|R
    ·linarith only[A,C,P,F,YD,K,J,x,un,av,hg,s,B,la,D,N,o,f,R]
    ·rcases ubS h.q.hp (by decide) (231) with O|O
     ·rcases h.cash67 with U|⟨U,YJ⟩
      ·linarith only[A,C,P,E,M,Q,l,K,J,g,s,I,D,N,o,f,R,U]
      ·linarith only[A,C,P,E,M,Q,l,K,J,av,s,B,I,D,N,o,f,R,U]
     ·linarith only[A,C,P,E,M,Q,l,K,J,g,uv,s,I,D,N,o,f,O]
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YH,o,m,YG⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (204) with R|R
    ·linarith only[A,C,F,YD,K,J,x,un,av,hg,s,B,la,D,N,YA,YG,f,R]
    ·rcases ubS h.q.hp (by decide) (205) with O|O
     ·rcases h.cash67 with U|⟨U,YJ⟩
      ·rcases step53 k (307) with V|V
       ·linarith only[A,C,F,YD,l,K,J,g,s,I,D,N,YA,YG,f,R,U,V]
       ·linarith only[A,C,E,M,Q,K,J,g,s,I,D,N,YA,YG,f,R,U,V]
      ·rcases h.uCases with V|⟨V,YN,YM,YL,YU⟩
       ·linarith only[A,C,E,M,Q,l,K,J,s,I,D,N,YA,YG,f,R,U,V]
       ·linarith only[A,C,F,YD,l,K,J,uv,hg,s,B,D,N,YA,YG,f,O,U,YM]
     ·linarith only[A,C,E,M,Q,l,K,J,g,uv,s,I,D,N,YA,YG,f,O]
   ·have f:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YH,o,m⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (179) with R|R
    ·rcases step53 e (0) with O|O
     ·linarith only[A,F,h.q.ha,YD,l,hg,s,B,D,R,O]
     ·linarith only[A,C,P,M,F,YD,K,J,x,g,av,hg,B,la,D,S,m,f,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[A,C,P,E,M,Q,K,J,g,av,ay,s,B,I,D,S,m,f,R,O]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with U|U
      ·rcases step53 k (333) with V|V
       ·linarith only[A,F,YD,l,ay,s,B,I,D,R,U,V]
       ·rcases h.cash67 with YK|⟨YK,YS⟩
        ·rcases ubS h.q.hp (by decide) (180) with YQ|YQ
         ·linarith only[A,C,P,E,M,Q,K,J,g,s,I,D,S,m,f,R,V,YK]
         ·linarith only[A,C,P,E,M,Q,K,h.pay.floor,g,ay,s,B,I,D,S,m,f,U,YK,YQ]
        ·linarith only[A,C,P,E,M,Q,K,av,s,B,I,D,S,m,f,R,V,YK,YS]
      ·rcases ubS h.q.hp (by decide) (180) with V|V
       ·linarith only[A,C,P,F,YD,l,K,J,um,g,ya,hg,s,B,D,S,m,f,U,V]
       ·linarith only[A,C,P,E,M,Q,l,K,J,g,uv,s,I,D,S,m,f,V]
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YH,o,m,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨R,n⟩|⟨R,n,YF,YC⟩|⟨R,n,YF,YC⟩|⟨R,n,YF,YC,YT⟩|⟨R,n,YF,YC,YT⟩
    ·rcases h.cash67 with O|⟨O,j⟩
     ·linarith only[A,R,O]
     ·linarith only[A,C,E,M,Q,K,av,s,B,W,lm,I,D,N,S,m,f,R,j]
    ·rcases ubS h.q.hp (by decide) (170) with O|O
     ·linarith only[A,C,F,Q,K,g,yn,ya,hg,s,B,D,N,S,m,f,R,YF,YC,O]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
      ·rcases step53 p (1679) with V|V
       ·linarith only[A,C,F,Q,K,g,ay,s,B,I,D,N,S,m,f,R,YC,O,U,V]
       ·linarith only[A,C,E,M,Q,K,g,ay,s,B,I,D,N,S,m,f,R,O,U,V]
      ·rcases h.ueM high with ⟨V,YN⟩|V|⟨V,YN,YM,YL⟩|⟨V,YN,YM,YL⟩
       ·linarith only[A,R,V]
       ·linarith only[A,ya,U,V]
       ·linarith only[A,C,M,Q,K,g,ya,s,B,I,D,N,S,m,f,R,n,YF,U,YL]
       ·linarith only[A,C,M,Q,K,g,ya,s,B,I,D,N,S,m,f,R,n,YF,U,YL]
    ·rcases h.ueM high with ⟨O,j⟩|O|⟨O,j,YB,d⟩|⟨O,j,YB,d⟩
     ·linarith only[A,R,O]
     ·rcases ubS h.q.hp (by decide) (170) with U|U
      ·linarith only[A,h.q.he.2,h.q.ha,hg,B,W,lm,n,U]
      ·linarith only[A,M,B,W,I,n,YF,O,U]
     ·linarith only[A,C,M,Q,K,g,s,B,I,D,N,S,m,f,R,n,j,YB,d]
     ·rcases ubS h.q.hp (by decide) (209) with U|U
      ·rcases ubS h.q.hp (by decide) (171) with V|V
       ·linarith only[A,C,M,Q,K,g,B,W,lm,I,D,N,S,m,f,R,n,d,V]
       ·linarith only[A,C,M,Q,K,g,s,B,YE,I,D,N,S,m,f,R,n,d,V]
      ·linarith only[A,C,M,Q,K,h.pay.floor,g,s,B,YE,I,D,N,S,m,f,R,n,U]
    ·rcases ubS h.q.hp (by decide) (171) with O|O
     ·linarith only[A,C,F,Q,K,g,s,B,lm,I,D,N,S,m,f,R,n,YC,O]
     ·linarith only[A,C,E,F,Q,K,g,s,B,YE,I,D,N,S,m,f,R,YC,O]
    ·rcases ubS h.q.hp (by decide) (171) with O|O
     ·linarith only[A,C,F,Q,K,g,s,B,lm,I,D,N,S,m,f,R,n,YC,O]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with U|U
      ·linarith only[A,C,E,M,Q,K,g,ay,s,B,I,D,N,S,m,f,R,YC,O,U]
      ·linarith only[A,C,E,F,Q,K,g,ya,s,B,YE,I,D,N,S,m,f,R,YC,U]
   ·have f:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YH,o⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨R,n⟩|R
    ·simp only at n
     rcases h.ubv high with ⟨O,j⟩|⟨O,j,YB,d⟩|⟨O,j,YB,d⟩|⟨O,j,YB,d,YP⟩|⟨O,j,YB,d,YP⟩
     ·linarith only[A,C,P,E,F,Q,K,h.pay.floor,av,s,B,W,lm,I,D,o,n,f,j]
     ·linarith only[A,C,P,E,F,Q,K,g,s,B,W,I,D,o,n,f,O,j,d]
     ·rcases h.ueM high with ⟨U,YJ⟩|U|⟨U,YJ,YR,YO⟩|⟨U,YJ,YR,YO⟩
      ·linarith only[A,O,U]
      ·linarith only[A,C,P,M,Q,K,g,B,W,lm,I,D,o,n,f,O,j,d,U]
      ·linarith only[A,C,P,M,Q,K,g,s,B,I,D,o,n,f,O,j,YJ,YR,YO]
      ·rcases ubS h.q.hp (by decide) (170) with V|V
       ·linarith only[A,h.q.he.2,h.q.hv.2,hg,lm,j,YJ,V]
       ·linarith only[A,C,P,M,Q,K,g,s,W,YE,lm,I,D,o,n,f,O,j,YO]
     ·linarith only[A,C,P,E,F,Q,K,g,s,B,lm,I,D,o,n,f,O,j,d]
     ·linarith only[A,C,P,E,F,Q,K,g,s,B,lm,I,D,o,n,f,O,j,d]
    ·rcases h.ubv high with ⟨O,j⟩|⟨O,j,YB,d⟩|⟨O,j,YB,d⟩|⟨O,j,YB,d,YP⟩|⟨O,j,YB,d,YP⟩
     ·linarith only[A,C,P,E,F,Q,K,h.pay.floor,av,s,B,W,lm,I,N,o,R,f,j]
     ·linarith only[A,C,P,E,F,Q,K,g,s,B,W,I,N,o,R,f,O,j,d]
     ·linarith only[A,C,P,M,Q,K,g,s,W,YE,lm,I,N,o,R,f,O,j,d]
     ·linarith only[A,C,P,E,F,Q,K,g,s,B,lm,I,N,o,R,f,O,j,d]
     ·linarith only[A,C,P,E,F,Q,K,g,s,B,lm,I,N,o,R,f,O,j,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,P,E,M,Q,l,K,J,x,un,av,B,W,lm,I,YI,y,y2,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,P,E,M,Q,l,K,J,x,un,av,cm,B,W,lm,I,y,y2,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,P,E,M,Q,K,J,x,g,av,B,W,lm,la,I,YI,y,y2,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6111 (z:Site74) (J:ℚ) (b:J+2048≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6111 z:=by
 have h:=pay ⟨30078957,23233379,-29860159,4467441,19502388,-23969689,-3706690,0,4000000010,52622873,603516,4014350,-10761298,1002818,1043838,0,532311⟩ (73559) (338475) ⟨by decide,by decide,by decide,jet76e357k0⟩
 dsimp only [F6111,holds,coords,R6111,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1353900:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1369k1:Rules53 .p 32 ⟨147828100,85943850,-142553969,40307486,47204328,-82023283,-31776898,-1829462,7269497,70254883,0,9543148,-17991166,57173,256424,2503769,1585242⟩:=by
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
  rcases cost with ⟨B,A,F,M⟩|⟨B,A,F,M,n⟩|⟨B,A⟩|⟨B,A,F⟩|⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases h.vCases with O|⟨O,m,YD,YC,YB,YA⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
    ·linarith only[D,h.q.he.1,I,h.q.hr,J,R,C,d,g,N,B,A,F,M,W]
    ·rcases step53 e (0) with V|V
     ·linarith only[D,G,J,h.so,R,E,j,s,S,B,A,F,M,O,W,V]
     ·linarith only[D,G,I,J,R,C,E,g,S,N,B,A,F,M,V]
   ·linarith only[D,G,J,R,C,d,S,x,Q,kz,B,A,F,M,O,m]
  ·linarith only[D,G,I,J,h.so,C,E,f,S,Q,N,B,A,F,M,n]
  ·rcases h.noGPay with O|⟨O,m⟩|O
   ·linarith only[D,K,P,h.q.he.1,J,R,E,f,j,S,Q,N,hz.hw,B,A,O]
   ·linarith only[D,K,P,G,I,J,R,E,f,o,S,Q,N,B,A,O]
   ·linarith only[D,K,P,G,I,J,R,C,E,f,o,S,Q,N,B,A]
  ·linarith only[D,K,P,G,I,J,C,E,f,o,S,Q,N,B,A,F]
  ·linarith only[D,K,P,G,I,J,R,C,E,f,o,S,Q,N,B,A]
  ·linarith only[D,K,l,G,J,h.so,R,E,j,s,S,x,U,B,A,F]
  ·linarith only[D,K,P,l,G,J,h.so,E,j,s,S,x,U,B,A,F]
  ·linarith only[D,K,P,l,G,J,h.so,R,E,j,s,S,x,U,B,A]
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
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,D⟩|⟨C,B,D⟩|⟨C,B⟩
  ·linarith only[h.q.hL,I,F,E,h.bi,h.so,h.cz,A,N,O,K,M,Q,gr,her,C,B]
  ·linarith only[h.q.hL,I,F,E,h.bi,h.so,h.cz,A,N,O,K,M,Q,gr,her,B,D]
  ·rcases hf with J|J
   ·linarith only[I,R,F,E,h.bi,h.so,h.cz,A,N,O,K,M,P,C,B,D,J]
   ·linarith only[I,R,F,h.bi,h.so,h.cz,A,S,U,K,M,P,her,C,B,D,J]
  ·linarith only[h.q.hL,I,R,F,E,h.bi,h.cz,A,N,O,K,M,hw,gr,her,C,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,F⟩|⟨C,F,K,Q⟩|⟨C,F,K,Q⟩|⟨C,F,K⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,h.q.ha,P,N,O,A,V,W,S,U,hk,hL,hX,C,F,E]
    ·linarith only[I,B,D,n,P,N,O,A,R,f,S,U,hs,hL,hX,C,F,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,h.q.hv.1,P,N,O,A,V,W,S,U,hk,C,F,K,Q,E]
    ·linarith only[I,B,D,n,P,N,O,A,R,f,S,U,hs,C,F,K,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,h.q.hv.1,P,N,O,A,V,W,S,U,hk,C,F,K,Q,E]
    ·linarith only[I,B,D,n,P,N,O,A,R,f,S,U,hs,C,F,K,Q,E]
   ·linarith only[I,D,h.q.hr,P,N,O,A,R,s,j,S,hs,rv,J,C,F,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[B,D,h.q.ha,P,N,O,A,V,W,S,m,hs,hL,lmu,xmu,J,y,C]
   ·linarith only[B,D,P,N,O,A,R,o,j,S,m,hk,rv,lmu,xmu,J,y,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,m⟩|⟨J,m⟩|⟨J,m⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,D,M,o⟩|⟨C,D,M⟩|⟨C,D,M⟩|⟨C,D⟩|⟨C,D,M,o⟩|⟨C,D,M⟩|⟨C,D,M,_⟩|⟨C,D⟩
   ·linarith only[W,n,s,h.b0,U,hg,hw,A,C]
   ·linarith only[W,n,s,h.b0,U,hg,hw,A,C]
   ·linarith only[F,I,W,s,U,N,B,d,V,hg,ie,hw,A,la,C,D,M]
   ·linarith only[F,S,I,K,E,O,U,N,B,un,d,V,hg,A,la,C,D]
   ·rcases h.vCases with Q|⟨Q,g,YI,YH,YG,YD⟩
    ·rcases ubS h.q.hp (by decide) (12) with P|P
     ·linarith only[F,K,W,n,s,U,N,x,d,V,hg,A,C,D,M,o,P]
     ·linarith only[F,f,E,O,U,N,x,d,V,A,J,C,D,M,o,Q,P]
    ·linarith only[F,K,E,n,O,U,N,B,V,hg,A,C,D,M,o,g,YD]
   ·rcases ubS h.q.hp (by decide) (11) with Q|Q
    ·linarith only[F,S,E,W,h.b0,N,B,x,d,V,hg,A,la,C,D,M,Q]
    ·linarith only[F,S,E,O,U,N,B,un,uv,V,ie,A,J,C,D,M,Q]
   ·rcases h.vCases with Q|⟨Q,g,YI,YH,YG,YD⟩
    ·rcases h.ubv high with ⟨P,j⟩|⟨P,j,YB,YA⟩|⟨P,j,YB,YA⟩|⟨P,j,YB,YA,YE⟩|⟨P,j,YB,YA,YE⟩
     ·linarith only[F,I,f,E,O,N,d,V,A,R,lm,J,C,D,M,Q,P]
     ·rcases ubS h.q.hp (by decide) (10) with YC|YC
      ·linarith only[F,I,K,W,s,O,N,x,V,hg,R,lm,C,D,M,P,YC]
      ·linarith only[F,I,f,E,O,N,x,V,A,J,C,D,M,Q,P,j,YC]
     ·linarith only[F,I,E,s,O,N,x,V,A,lm,J,C,D,M,Q,P,j]
     ·linarith only[F,I,f,O,N,x,V,ie,A,lm,J,C,D,M,Q,P,j]
     ·linarith only[F,I,f,O,N,x,V,ie,A,lm,J,C,D,M,Q,P,j]
    ·linarith only[F,I,K,E,O,N,B,V,A,R,J,C,D,M,Q,g,YD]
   ·rcases se J C with ⟨Q,g⟩|Q
    ·simp only at g
     rcases h.vCases with P|⟨P,j,YB,YA,YE,YF⟩
     ·linarith only[F,S,I,f,E,O,N,x,d,V,A,R,lm,J,C,D,P]
     ·linarith only[F,S,I,K,E,O,N,B,V,A,R,J,C,D,P,j,YF]
    ·linarith only[F,S,I,E,n,O,N,B,uv,V,ie,A,R,high.w5,J,D,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 J with l|⟨l,YJ⟩|l
   ·linarith only[S,I,K,E,O,U,N,B,un,d,V,A,la,J,m,y,l]
   ·linarith only[I,K,E,O,U,N,B,un,d,V,A,la,J,m,y,l,YJ]
   ·linarith only[S,I,K,E,O,U,N,B,uv,V,A,R,high.w5,J,m,y,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,I,K,E,O,U,N,x,d,V,cm,A,R,lm,la,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[S,I,K,E,O,U,N,x,d,V,cm,A,R,lm,la,m,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6132 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F6132 z:=by
 have h:=pay ⟨147828100,85943850,-142553969,40307486,47204328,-82023283,-31776898,-1829462,7269497,70254883,0,9543148,-17991166,57173,256424,2503769,1585242⟩ ⟨by decide,by decide,by decide,cast76xt1369k1⟩
 dsimp only [F6132,holds,coords,R6132,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt629k11:EvenRules53 32 ⟨31205205,16615283,-47305943,15107168,9611076,-11143538,-13967288,-810333,3216452,12459636,0,4456843,120,0,0,0,0⟩:=by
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
  rcases cost with J|J|J
  ·rcases ubS h.q.hp (by decide) (1) with m|m
   ·rcases h.vCases with P|⟨P,o,YB,YA,l,g⟩
    ·rcases h.ucJ with ⟨V,E⟩|⟨V,E⟩|⟨V,E,N,j⟩|⟨V,E,N,j⟩|⟨V,E,N,j⟩|⟨V,E,N,j⟩|⟨V,E,N,j⟩
     ·linarith only[A,F,K,Q,x,O,W,R,L,J,P,V]
     ·rcases ubS h.q.hp (by decide) (0) with C|C
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
       ·rcases step53 i (0) with U|U
        ·linarith only[A,D,h.q.hr,F,O,f,L,J,C,M,U]
        ·rcases step53 k (-1) with S|S
         ·linarith only[A,D,G,h.q.hr,K,B,O,R,J,M,S]
         ·linarith only[A,G,F,B,O,R,J,C,M,U,S]
       ·rcases step53 i (0) with U|U
        ·linarith only[A,D,F,Q,O,f,W,L,J,C,M,U]
        ·rcases step53 k (-1) with S|S
         ·linarith only[A,D,G,h.q.hr,K,B,O,W,R,s,J,S]
         ·linarith only[A,G,F,B,O,W,R,s,J,C,U,S]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with M|M
       ·linarith only[A,F,K,O,f,R,L,J,P,C,M]
       ·linarith only[I,D,Q,W,R,m,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with C|C
      ·linarith only[A,D,F,K,O,f,R,L,J,E,N,C]
      ·linarith only[A,I,D,F,K,O,f,W,R,J,E,C]
     ·rcases ubS h.q.hp (by decide) (0) with C|C
      ·linarith only[I,J,E,N,C]
      ·linarith only[A,F,K,O,f,W,R,L,J,P,E,C]
     ·rcases ubS h.q.hp (by decide) (0) with C|C
      ·linarith only[I,J,E,N,C]
      ·linarith only[A,F,K,O,f,W,R,L,J,P,E,C]
     ·rcases ubS h.q.hp (by decide) (0) with C|C
      ·linarith only[I,J,E,N,C]
      ·linarith only[A,F,K,O,f,W,R,L,J,P,E,C]
     ·rcases ubS h.q.hp (by decide) (0) with C|C
      ·linarith only[I,J,E,N,C]
      ·linarith only[A,F,K,O,f,W,R,L,J,P,E,C]
    ·linarith only[A,h.q.he.1,G,F,B,O,W,L,J,m,P,o]
   ·linarith only[A,h.q.hi,G,F,K,B,Q,O,W,R,J,m]
  ·linarith only[A,h.q.he.1,D,G,F,K,B,Q,O,W,L,J]
  ·linarith only[A,I,h.q.hi,F,K,B,Q,O,W,R,n,J]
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
  rcases ubV hb0 (by decide) (0) with L|L
  ·rcases ubS h.q.hp (by decide) (1) with P|P
   ·rcases h.vCases with O|⟨O,V,U,S,m,j⟩
    ·rcases step53 k (0) with C|C
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
      ·linarith only[B,h.q.hr,K,W,A,f,I,J,R,L,O,D]
      ·rcases step53 i (0) with N|N
       ·linarith only[B,h.q.he.1,h.q.hv.1,K,W,A,F,I,Q,J,C,D,N]
       ·linarith only[B,E,K,W,A,F,f,I,Q,J,R,L,N]
     ·linarith only[B,h.q.he.2,M,K,A,F,I,Q,J,L,P,O,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with C|C
     ·rcases step53 k (1) with D|D
      ·linarith only[B,M,E,K,A,I,J,R,U,S,C,D]
      ·linarith only[B,M,E,K,W,A,I,J,R,L,C,D]
     ·linarith only[Q,V,C]
   ·linarith only[B,M,E,K,W,A,F,I,Q,J,R,L,P]
  ·linarith only[B,M,E,K,W,A,F,I,Q,J,R,hw,L]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with V|⟨V,d,Z2,Z3,Z4,Z5⟩
  ·rcases ubV hb0 (by decide) (2) with F|F
   ·rcases ubS h.q.hp (by decide) (12) with D|D
    ·linarith only[O,C,U,A,P,R,f,s,S,B,la,F,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with L|L
     ·rcases step53 e (0) with J|J
      ·rcases step53 k (19) with N|N
       ·linarith only[O,E,U,A,P,f,s,S,D,L,J,N]
       ·linarith only[Q,E,U,A,P,ay,f,S,B,F,L,J,N]
      ·linarith only[C,E,U,A,P,ay,f,B,V,F,D,L,J]
     ·linarith only[E,U,A,P,R,f,s,S,B,V,F,D,L]
   ·rcases h.bucket s with D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩
    ·rcases l (0) Q M A with L|L|L
     ·rcases ubS h.q.hp (by decide) (11) with J|J
      ·linarith only[I,C,E,A,P,R,S,K,x,V,F,D,J]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with N|N
       ·linarith only[I,E,A,P,S,K,V,F,D,L,J,N]
       ·linarith only[I,E,A,P,R,S,B,K,V,F,D,L,N]
     ·rcases ubS h.q.hp (by decide) (10) with J|J
      ·linarith only[I,O,E,A,P,R,S,B,W,F,D,L,J]
      ·linarith only[I,M,Q,E,A,P,av,R,B,F,D,L,J]
     ·rcases ubS h.q.hp (by decide) (11) with J|J
      ·linarith only[I,C,E,A,P,R,S,K,x,V,F,D,J]
      ·rcases l (1) Q M A with N|N|N
       ·linarith only[I,E,A,P,R,S,B,K,V,F,D,J,N]
       ·linarith only[I,M,Q,E,A,P,R,B,V,F,D,J,N]
       ·rcases ubS h.q.hp (by decide) (12) with m|m
        ·linarith only[h.q.he.2,O,C,s,B,K,N,m]
        ·rcases l (2) Q M A with j|j|j
         ·linarith only[I,E,A,P,R,S,B,K,V,F,D,m,j]
         ·linarith only[I,M,Q,E,A,P,R,B,V,F,D,m,j]
         ·rcases ubS h.q.hp (by decide) (13) with g|g
          ·linarith only[h.q.he.2,O,C,s,B,K,j,g]
          ·linarith only[I,M,E,A,P,R,S,B,K,V,F,D,g]
    ·linarith only[C,E,U,A,P,R,S,B,x,la,V,D,n]
    ·rcases ubV hb0 (by decide) (7) with L|L
     ·linarith only[O,C,E,U,A,P,R,f,S,B,la,D,L]
     ·rcases ubV hb0 (by decide) (8) with J|J
      ·rcases ubS h.q.hp (by decide) (31) with N|N
       ·linarith only[h.q.he.2,O,C,h.q.ha,x,D,N]
       ·linarith only[E,U,A,P,R,f,S,W,x,V,D,J,N]
      ·linarith only[M,E,A,P,R,f,S,B,K,x,V,D,J]
    ·linarith only[C,E,U,A,P,R,f,S,B,x,la,V,n]
  ·rcases h.bucket s with F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩
   ·rcases ubV hb0 (by decide) (2) with D|D
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with L|L
     ·linarith only[I,C,E,U,A,P,s,S,B,V,d,D,L]
     ·linarith only[R,d,L]
    ·linarith only[I,Q,E,A,P,R,S,B,W,V,d,F,D]
   ·linarith only[C,E,U,A,P,R,S,B,W,V,d,F,o]
   ·rcases ubV hb0 (by decide) (7) with D|D
    ·linarith only[C,E,U,A,P,R,f,S,B,V,d,F,D]
    ·linarith only[Q,E,A,P,R,f,S,B,W,V,d,F,D]
   ·linarith only[C,E,U,A,P,R,f,S,B,W,V,d,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6149 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F6149 z:=by
 have h:=pay ⟨31205205,16615283,-47305943,15107168,9611076,-11143538,-13967288,-810333,3216452,12459636,0,4456843,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt629k11⟩⟩
 dsimp only [F6149,holds,coords,R6149,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa448k2:Rules53 .p 16 ⟨43407712,33862928,-21141229,8049874,16097373,-24147107,-6267350,712053,1926343,14431846,562704,3433550,-8463245,3429551,917976,0,798576⟩:=by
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
  rcases cost with ⟨F,E,s,m⟩|⟨F,E,s,m,YD⟩|⟨F,E⟩|⟨F,E,s⟩|⟨F,E⟩|⟨F,E,s⟩|⟨F,E,s⟩|⟨F,E⟩
  ·rcases h.ucJ with ⟨J,S⟩|⟨J,S⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩
   ·linarith only[B,Q,A,I,h.so,K,N,ue,V,x,P,F,E,m,J]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·rcases step53 i (0) with R|R
     ·linarith only[B,A,h.q.hK,h.b0,I,K,N,un,U,V,x,P,F,E,m]
     ·linarith only[B,A,O,I,h.so,K,N,U,V,g,F,E,m,J,R]
    ·linarith only[B,Q,A,I,K,N,G,un,U,ue,ya,P,F,E,m,M]
   ·linarith only[B,f,Q,A,I,K,N,U,W,P,F,E,m,J,S,n]
   ·linarith only[B,f,Q,A,I,K,N,U,W,P,F,E,m,J,S,n]
   ·linarith only[B,f,Q,A,I,K,N,U,W,P,F,E,m,J,S,n]
   ·linarith only[B,Q,A,I,K,U,W,g,P,F,E,m,J,S,n,j]
   ·linarith only[B,Q,A,I,K,U,W,g,P,F,E,m,J,S,n,j]
  ·linarith only[B,Q,A,I,h.so,N,YB,U,ue,V,P,F,E,m,YD]
  ·rcases h.ucJ with ⟨J,S⟩|⟨J,S⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩|⟨J,S,n,j⟩
   ·linarith only[B,C,A,O,h.q.ha,I,K,N,ur,V,x,P,hz.hw,F,E,S]
   ·linarith only[B,C,f,Q,I,K,G,U,ue,W,rb,g,F,E,J,S]
   ·rcases h.ucM with M|M|M|M|⟨M,o⟩|M|M|M
    ·linarith only[J,M]
    ·linarith only[S,M]
    ·linarith only[B,C,D,Q,A,O,I,K,U,V,P,F,E,J,j,M]
    ·linarith only[B,C,D,Q,A,I,K,G,U,V,W,P,F,E,J,M]
    ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,o]
    ·linarith only[B,C,D,A,h.q.hv.2,I,K,U,V,W,P,F,E,J,n,M]
    ·linarith only[B,C,D,A,I,K,G,un,U,V,W,x,P,F,E,M]
    ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,M]
   ·rcases h.zero67 with M|M|M|⟨M,o⟩|M|M|M
    ·linarith only[J,M]
    ·linarith only[S,M]
    ·linarith only[B,C,D,Q,A,I,K,G,U,V,W,P,F,E,J,M]
    ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,o]
    ·linarith only[B,C,D,Q,A,O,I,K,U,V,P,F,E,J,j,M]
    ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,M]
    ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,M]
   ·linarith only[B,C,D,A,I,K,U,V,W,g,P,F,E,J,n,j]
   ·rcases h.zero67 with M|M|M|⟨M,o⟩|M|M|M
    ·linarith only[J,M]
    ·linarith only[S,M]
    ·linarith only[B,C,D,Q,A,I,K,G,U,V,W,P,F,E,J,M]
    ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,o]
    ·linarith only[B,C,D,Q,A,O,I,K,U,V,P,F,E,J,j,M]
    ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,M]
    ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,M]
   ·rcases h.noGPay with M|⟨M,o⟩|M
    ·rcases h.zero67 with R|R|R|⟨R,YC⟩|R|R|R
     ·linarith only[J,R]
     ·linarith only[S,R]
     ·linarith only[B,C,D,Q,A,I,K,G,U,V,W,P,F,E,J,R]
     ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,YC]
     ·linarith only[B,C,D,A,O,I,K,U,V,W,P,F,E,J,j,R]
     ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,R]
     ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,R]
    ·linarith only[J,M]
    ·rcases h.zero67 with R|R|R|⟨R,YC⟩|R|R|R
     ·linarith only[J,R]
     ·linarith only[S,R]
     ·linarith only[B,C,D,Q,A,I,K,G,U,V,W,P,F,E,J,R]
     ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,YC]
     ·linarith only[B,C,D,A,O,I,K,U,V,W,P,F,E,J,j,R]
     ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,R]
     ·linarith only[B,C,D,A,O,I,K,G,U,V,W,P,F,E,J,R]
  ·linarith only[B,C,Q,A,I,N,YB,un,V,x,P,hz.hw,F,E,s]
  ·rcases h.noGPay with J|⟨J,S⟩|J
   ·rcases h.ucJ with ⟨M,o⟩|⟨M,o⟩|⟨M,o,l,d⟩|⟨M,o,l,d⟩|⟨M,o,l,d⟩|⟨M,o,l,d⟩|⟨M,o,l,d⟩
    ·linarith only[B,C,D,A,O,I,K,N,av,V,x,P,F,E,J,o]
    ·linarith only[B,C,A,h.q.hv.2,h.so,K,N,G,U,W,g,F,E,J,M,o]
    ·linarith only[B,C,D,A,O,I,K,G,U,W,P,F,E,J,M,d]
    ·linarith only[B,C,A,I,K,G,re,U,W,g,P,F,E,J,M,d]
    ·linarith only[B,C,D,A,I,K,U,V,W,g,P,F,E,M,l,d]
    ·linarith only[B,C,I,K,G,re,U,W,g,x,P,F,E,J,M,d]
    ·linarith only[B,C,A,I,K,G,un,U,W,g,x,P,F,E,J,d]
   ·linarith only[B,C,A,h.q.ha,I,K,N,h.pay.floor,av,V,x,P,hz.hw,F,E,S]
   ·linarith only[B,C,D,A,h.q.ha,I,K,U,av,V,g,P,az,F,E,J]
  ·linarith only[B,C,f,Q,I,h.so,K,N,U,uk,V,g,YA,F,s]
  ·linarith only[B,C,f,Q,I,h.so,N,U,uk,V,g,YA,F,E,s]
  ·rcases ubS h.q.hp (by decide) (3) with J|J
   ·linarith only[A,g,YA,F,J]
   ·rcases ubV hb0 (by decide) (-3) with M|M
    ·linarith only[B,C,f,Q,I,K,N,YB,U,uk,V,kz,YA,E,M]
    ·linarith only[B,C,f,Q,I,h.so,K,N,U,uk,W,g,az,E,J,M]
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
  rcases ucN cost hp with ⟨F,B⟩|⟨F,B,J⟩|⟨F,B,J⟩|⟨F,B⟩
  ·rcases hf with C|C
   ·linarith only[K,E,I,Q,W,P,A,D,j,S,m,M,O,N,B,C]
   ·linarith only[K,E,I,f,h.q.ha,Q,W,P,A,D,U,M,O,N,F,B,C]
  ·rcases hf with C|C
   ·linarith only[K,E,I,R,Q,W,P,A,V,S,M,O,N,B,J,C]
   ·linarith only[K,E,I,f,h.q.ha,Q,W,P,A,D,U,M,O,N,B,J,C]
  ·rcases hf with C|C
   ·linarith only[E,I,R,Q,W,P,A,V,S,M,O,N,F,B,J,C]
   ·linarith only[I,f,h.q.ha,Q,P,A,D,U,M,O,N,ef,her,F,B,J,C]
  ·rcases hf with C|C
   ·linarith only[K,E,I,R,Q,W,P,A,V,S,M,O,N,ef,B,C]
   ·linarith only[K,E,I,R,Q,P,A,D,S,U,M,O,hw,her,F,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,U,R⟩|⟨F,K,U,R⟩|⟨F,K,U⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,N,W,Q,O,P,A,B,f,S,V,hs,hL,F,K,E]
    ·linarith only[I,C,D,s,Q,O,P,A,j,m,S,V,hs,hL,F,K,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,N,W,Q,O,P,A,B,f,S,V,hs,F,K,R,E]
    ·linarith only[I,C,D,s,Q,O,P,A,j,m,S,V,hs,F,K,R,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,N,W,Q,O,P,A,B,f,S,V,hs,F,K,R,E]
    ·linarith only[I,C,D,s,Q,O,P,A,j,m,S,V,hs,F,K,R,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,N,W,Q,O,P,A,B,f,n,S,hs,lmu,J,U,E]
    ·linarith only[I,D,h.q.hs,Q,O,P,A,B,x,n,S,hs,rv,J,F,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,N,W,Q,O,P,A,B,f,S,o,hs,hL,lmu,J,y,F]
   ·linarith only[C,D,Q,O,P,A,B,j,n,S,o,hk,rv,lmu,J,y,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,YE⟩|⟨E,YE⟩|⟨E,YE⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,O,R,YG⟩|⟨I,O,R⟩|⟨I,O,R⟩|⟨I,O⟩|⟨I,O,R,YG⟩|⟨I,O,R⟩|⟨I,O,R,_⟩|⟨I,O⟩
   ·linarith only[C,s,x,YA,n,hg,hw,A,I]
   ·linarith only[C,s,x,YA,n,hg,hw,A,I]
   ·linarith only[F,C,YA,n,J,B,U,o,av,yn,hg,hw,A,la,I,O,R]
   ·rcases ubS h.q.hp (by decide) (6) with P|P
    ·linarith only[D,C,s,x,YA,n,hg,A,I,P]
    ·rcases ubS h.q.hp (by decide) (7) with N|N
     ·linarith only[F,M,K,C,YA,n,J,B,o,av,yn,hg,A,la,I,O,P]
     ·linarith only[F,M,j,K,Q,n,J,B,o,av,ay,ie,A,E,I,O,N]
   ·rcases ubS h.q.hp (by decide) (6) with P|P
    ·rcases step53 i (0) with N|N
     ·linarith only[F,D,C,x,YA,Q,J,B,o,av,yn,hg,A,la,I,O,YG]
     ·linarith only[F,D,C,x,n,J,B,o,av,yn,hg,A,la,I,O,YG,N]
    ·linarith only[F,j,K,Q,n,J,B,o,av,ay,ie,A,E,I,O,YG,P]
   ·rcases ubS h.q.hp (by decide) (5) with P|P
    ·rcases step53 i (0) with N|N
     ·linarith only[D,C,x,YA,hg,A,la,I,P,N]
     ·rcases ubS h.q.hp (by decide) (4) with V|V
      ·linarith only[D,C,s,x,hg,lm,V]
      ·rcases step53 b (0) with f|f
       ·rcases h.cash67 with YC|⟨YC,YL⟩
        ·linarith only[F,M,C,n,J,B,o,yn,ie,E,I,R,N,V,f,YC]
        ·linarith only[F,M,D,C,n,J,B,av,yn,A,E,I,R,N,V,f,YC]
       ·linarith only[F,M,D,C,J,B,o,av,yn,hg,A,la,I,R,N,V,f]
    ·rcases h.ueM high with ⟨N,W⟩|N|⟨N,W,l,g⟩|⟨N,W,l,g⟩
     ·linarith only[F,M,D,K,C,Q,n,J,B,av,ay,A,E,I,R,P,N]
     ·rcases h.cash67 with V|⟨V,YT⟩
      ·linarith only[F,M,j,K,Q,J,B,o,yn,ie,A,E,I,R,P,N,V]
      ·linarith only[F,M,j,K,Q,J,B,av,yn,ie,A,E,I,R,P,N,V]
     ·rcases ubS h.q.hp (by decide) (6) with V|V
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
       ·linarith only[ay,W,f]
       ·rcases step53 e (0) with YC|YC
        ·linarith only[C,YA,n,hg,ie,A,I,W,V,YC]
        ·linarith only[F,M,K,Q,n,J,B,o,A,E,I,R,P,N,W,f,YC]
      ·linarith only[F,M,j,K,Q,n,J,B,o,ay,ie,A,E,I,R,N,V]
     ·linarith only[F,M,K,C,Q,n,J,B,o,ay,A,E,I,R,P,N,l]
   ·rcases h.ubv high with ⟨P,m⟩|⟨P,m,YD,YB⟩|⟨P,m,YD,YB⟩|⟨P,m,YD,YB,YK⟩|⟨P,m,YD,YB,YK⟩
    ·linarith only[F,K,Q,J,B,uv,av,ay,ie,A,S,lm,E,I,O,R,m]
    ·rcases ubS h.q.hp (by decide) (4) with N|N
     ·linarith only[D,C,s,x,hg,lm,N]
     ·linarith only[F,Q,J,o,yn,A,S,lm,E,I,O,R,P,m,YD,YB,N]
    ·rcases h.ueM high with ⟨N,W⟩|N|⟨N,W,l,g⟩|⟨N,W,l,g⟩
     ·linarith only[P,N]
     ·linarith only[F,D,K,Q,J,o,yn,A,S,lm,E,I,O,R,P,YB,N]
     ·linarith only[F,K,Q,J,o,ay,ie,A,E,I,O,R,P,m,W,l,g]
     ·linarith only[F,D,K,Q,J,B,o,ay,A,S,lm,E,I,O,R,P,g]
    ·rcases ubS h.q.hp (by decide) (5) with N|N
     ·linarith only[C,s,hg,ie,A,lm,m,N]
     ·linarith only[F,j,C,Q,J,o,ay,ie,A,lm,E,I,O,R,P,YB,N]
    ·linarith only[F,j,C,Q,J,o,ay,ie,A,lm,E,I,O,R,P,m,YB]
   ·rcases se E I with ⟨P,m⟩|P
    ·simp only at m
     rcases h.ubv high with ⟨N,W⟩|⟨N,W,l,g⟩|⟨N,W,l,g⟩|⟨N,W,l,g,YO⟩|⟨N,W,l,g,YO⟩
     ·linarith only[F,M,Q,J,B,h.pay.floor,uv,av,ay,ie,A,S,lm,E,I,O,W]
     ·rcases ubS h.q.hp (by decide) (5) with V|V
      ·rcases h.vCases with f|⟨f,YH,YJ,YI,YN,YM⟩
       ·linarith only[F,M,C,Q,J,o,yn,A,S,lm,E,I,O,N,W,l,g]
       ·linarith only[D,s,hg,A,S,V,f,YH]
      ·linarith only[F,M,K,Q,J,o,ay,ie,A,E,I,O,N,W,l,g,V]
     ·rcases ubS h.q.hp (by decide) (5) with V|V
      ·rcases h.vCases with f|⟨f,YH,YJ,YI,YN,YM⟩
       ·linarith only[F,M,D,Q,J,o,yn,A,lm,E,I,O,N,W,g,V,f]
       ·linarith only[D,hg,A,S,l,V,f]
      ·rcases h.ueM high with ⟨f,YH⟩|f|⟨f,YH,YJ,YI⟩|⟨f,YH,YJ,YI⟩
       ·linarith only[N,f]
       ·linarith only[K,A,S,E,W,l,V,f]
       ·linarith only[F,M,K,Q,J,o,ay,ie,A,E,I,O,N,W,V,YJ,YI]
       ·rcases h.vCases with YC|⟨YC,YL,YS,YR,YQ,YP⟩
        ·linarith only[F,M,D,K,Q,J,o,ay,A,high.w5,E,I,O,N,V,YI,YC]
        ·linarith only[YH,YL]
     ·linarith only[F,M,j,C,Q,J,o,ay,ie,A,lm,E,I,O,N,W,g]
     ·linarith only[F,M,j,C,Q,J,o,ay,ie,A,lm,E,I,O,N,W,g]
    ·linarith only[F,M,D,s,Q,J,U,h.pay.floor,o,av,yn,A,S,lm,E,O,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 E with d|⟨d,YF⟩|d
   ·linarith only[M,D,K,C,YA,J,B,U,o,av,yn,A,la,E,YE,y,d]
   ·linarith only[D,K,C,YA,J,B,U,o,av,yn,A,la,E,YE,y,d,YF]
   ·linarith only[M,D,K,Q,J,B,U,o,av,yn,A,S,lm,E,YE,y,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with d|⟨d,YF,YU⟩|d
   ·linarith only[M,D,K,C,YA,J,B,U,o,av,yn,cm,A,la,E,y,d]
   ·rcases h.ubv high with ⟨P,m⟩|⟨P,m,YD,YB⟩|⟨P,m,YD,YB⟩|⟨P,m,YD,YB,YK⟩|⟨P,m,YD,YB,YK⟩
    ·linarith only[D,K,Q,n,J,B,av,yn,cm,A,lm,la,E,y,d,YF,P]
    ·linarith only[K,C,x,YA,J,B,o,yn,cm,A,la,E,y,d,YF,P,YD]
    ·rcases ubS h.q.hp (by decide) (15) with N|N
     ·linarith only[D,x,A,S,lm,E,m,N]
     ·linarith only[K,Q,n,J,B,o,yn,cm,A,E,y,d,YF,P,m,YD,N]
    ·linarith only[C,YA,n,J,B,o,ay,cm,ie,A,lm,E,y,d,YF,P,m]
    ·linarith only[C,YA,n,J,B,o,ay,cm,ie,A,lm,E,y,d,YF,P,m]
   ·linarith only[M,D,Q,J,B,U,h.pay.floor,o,av,yn,cm,A,S,lm,E,y,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,D,K,Q,J,B,U,o,av,yn,cm,A,S,lm,la,YE,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6165 (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤T0 16 z d):F6165 z:=by
 have h:=pay ⟨43407712,33862928,-21141229,8049874,16097373,-24147107,-6267350,712053,1926343,14431846,562704,3433550,-8463245,3429551,917976,0,798576⟩ ⟨by decide,by decide,by decide,cast76xa448k2⟩
 dsimp only [F6165,holds,coords,R6165,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1028k0:MixRules62 .aux 256 ⟨229767846,180279917,-276471664,59982684,196294102,-93669528,-88481149,-40651778,52564139,343631922,0,118713784,-52564009,4000000002,6860284,0,750157⟩ 1235357:=by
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
  rcases cost with ⟨B,F,YD,W⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩
  ·rcases uqn (mix) B (by decide) with ⟨V,J,j,m⟩|⟨V,J,j,m,YC⟩
   ·rcases ubS h.q.hp (by decide) (0) with P|P
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[D,Q,M,K,o,N,A,R,O,x,F,W,m,P,S]
     ·rcases step53 i (0) with YA|YA
      ·linarith only[D,Q,K,N,A,C,ue,U,O,B,F,W,m,P,S,YA]
      ·linarith only[D,Q,M,o,N,A,U,ez,R,ar,hz.hw,B,F,W,m,YA]
    ·linarith only[D,n,E,h.b0,o,N,A,C,U,ez,R,B,F,W,m,P]
   ·linarith only[D,n,K,o,A,C,re,l,U,R,O,B,F,W,m,YC]
  ·rcases uhz (mix) B (by decide) with ⟨V,J⟩|⟨V,J,j⟩
   ·rcases h.noGPay with P|⟨P,YB⟩|P
    ·linarith only[G,Q,E,h.b0,o,az,hz.hw,B,P]
    ·linarith only[D,I,G,E,M,K,N,C,U,R,O,hz.hw,B,F,J,P]
    ·rcases h.ucJ with ⟨S,f⟩|⟨S,f⟩|⟨S,f,g,d⟩|⟨S,f,g,d⟩|⟨S,f,g,d⟩|⟨S,f,g,d⟩|⟨S,f,g,d⟩
     ·linarith only[D,I,G,E,M,K,N,C,U,R,O,hz.hw,B,F,J,S]
     ·linarith only[D,I,n,K,N,C,l,s,uv,U,ez,R,B,F,J,f]
     ·linarith only[D,I,G,E,K,N,C,l,s,U,R,O,hz.hw,B,F,J]
     ·linarith only[D,I,G,Q,E,K,N,C,l,s,U,R,O,B,F,J]
     ·linarith only[D,I,G,Q,E,M,K,N,C,l,s,U,O,B,F,J]
     ·linarith only[D,I,G,E,M,K,N,C,l,s,U,O,hz.hw,B,F,J]
     ·linarith only[D,I,G,E,M,K,N,C,l,s,U,O,hz.hw,B,F,J]
   ·linarith only[D,I,G,E,M,K,A,C,U,R,O,hz.hw,B,F,J,j]
  ·obtain ⟨V,J⟩:=ugc (mix) B (by decide)
   linarith only[D,I,G,E,M,K,N,A,C,U,R,O,hz.hw,B,F,J]
  ·obtain ⟨V,J⟩:=ugT (mix) B (by decide)
   rcases h.noGPay with P|⟨P,YB⟩|P
   ·linarith only[G,Q,E,h.b0,o,az,hz.hw,B,P]
   ·linarith only[D,I,G,E,M,K,N,C,U,R,O,hz.hw,B,F,J,P]
   ·linarith only[D,I,G,E,M,K,N,A,C,U,R,O,hz.hw,B,F,J]
  ·rcases uqo (mix) B (by decide) with ⟨V,J,j⟩|⟨V,J,j⟩|⟨V,J⟩
   ·linarith only[D,I,n,K,o,N,A,C,s,uk,U,ez,x,B,F,j]
   ·linarith only[D,I,n,K,o,A,C,s,uk,U,ez,x,B,F,J,j]
   ·linarith only[D,I,n,K,o,N,A,C,s,uk,U,ez,x,F,V,J]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨J,D⟩|⟨J,D,O⟩
   ·linarith only[K,I,F,f,W,P,A,E,V,R,U,Q,S,gr,B,C,D]
   ·linarith only[K,I,F,f,W,P,A,E,V,R,U,Q,S,gr,B,C,O]
  ·obtain ⟨J,D,O⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with N|N
   ·linarith only[K,I,F,f,W,P,A,E,V,R,U,Q,S,B,C,O,N]
   ·linarith only[K,I,h.q.hv.1,h.q.ha,f,W,P,A,j,R,U,Q,S,B,C,O,N]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨J,D,O⟩|⟨J,D⟩
   ·rcases hf with N|N
    ·linarith only[I,F,f,W,P,A,E,V,R,U,Q,S,M,J,D,O,N]
    ·linarith only[I,F,f,W,P,A,j,R,U,Q,S,gr,M,J,D,O,N]
   ·linarith only[K,F,h.bi,P,A,E,V,R,U,Q,S,hw,gr,her,M,J,D]
  ·obtain ⟨J,D⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[K,F,h.bi,P,A,E,V,R,U,Q,S,hw,gr,her,B,M,D]
  ·obtain ⟨J,D⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[K,F,h.bi,P,A,E,V,R,U,Q,S,hw,gr,her,B,C,D]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=f;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·rcases ubS h.q.hp (by decide) (134) with S|S
     ·linarith only[D,n,h.q.ha,F,I,A,W,O,Q,P,hk,hs,hL,wx0,wx1,wx3,C,S]
     ·linarith only[D,B,J,K,F,I,A,V,O,Q,P,hs,hL,wx0,wx1,wx3,C,S]
    ·linarith only[D,B,J,K,F,I,A,N,V,O,Q,P,hs,hL,wx0,wx1,wx3,C]
   ·rcases nu with C|C
    ·linarith only[D,B,n,h.q.ha,K,F,I,A,W,O,Q,P,hs,wx0,wx1,wx3,wx7,C]
    ·linarith only[D,B,J,K,F,I,A,N,V,O,Q,P,hs,wx0,wx1,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[D,B,n,h.q.ha,K,F,I,A,W,O,Q,P,hs,wx0,wx1,wx3,wx7,C]
    ·linarith only[D,B,J,K,F,I,A,N,V,O,Q,P,hs,wx0,wx1,wx3,wx7,C]
   ·linarith only[D,B,J,f,K,F,I,A,N,j,O,P,hs,E,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with U|U
   ·linarith only[B,J,f,K,F,I,A,W,o,O,m,P,hs,lmu,E,y71,w71,U]
   ·linarith only[B,f,K,F,I,A,N,j,O,m,P,hs,rv,lmu,E,y71,w71,U]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with K|⟨K,s⟩|⟨K,s⟩|⟨K,s⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY K
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨A,J,I,YA⟩|⟨A,J,I⟩|⟨A,J,I⟩|⟨A,J⟩|⟨A,J,I,YA⟩|⟨A,J,I⟩|⟨A,J,I,_⟩|⟨A,J⟩
   ·obtain ⟨o,V,P,YG⟩:=compatibleMain67x0 (extra) A (by decide)
    linarith only[F,h.q.hv.2,h.q.ha,j,S,d,hw,B,A]
   ·obtain ⟨o,V,P⟩:=compatibleMain67x1 (extra) A (by decide)
    linarith only[F,h.q.hv.2,h.q.ha,j,S,d,hw,B,A]
   ·obtain ⟨o,V,P⟩:=uqj (extra) A (by decide)
    linarith only[E,F,j,S,M,C,x,av,W,d,n,hw,B,A,J,I,P]
   ·obtain ⟨o,V⟩:=uqk (extra) A (by decide)
    linarith only[E,O,D,F,j,S,M,C,x,av,W,d,n,B,A,J,V]
   ·obtain ⟨o,V,P,YG⟩:=uql (extra) A (by decide)
    linarith only[E,D,F,j,S,M,C,x,av,W,d,n,B,A,J,YA,YG]
   ·obtain ⟨o,V,P⟩:=uqm (extra) A (by decide)
    rcases ubS h.q.hp (by decide) (89) with R|R
    ·linarith only[E,O,F,j,S,M,C,x,av,W,d,n,B,A,I,P,R]
    ·rcases h.ueM high with ⟨m,YC⟩|m|⟨m,YC,YF,YH⟩|⟨m,YC,YF,YH⟩
     ·linarith only[E,O,D,N,j,S,M,av,W,d,n,B,A,I,P,R,m]
     ·linarith only[E,O,D,N,f,M,C,g,W,n,B,K,A,I,P,R,m]
     ·rcases ubS h.q.hp (by decide) (90) with YB|YB
      ·linarith only[E,O,F,j,S,M,x,g,W,d,n,B,A,I,P,YC,YB]
      ·linarith only[E,O,D,N,j,S,M,x,g,W,d,n,B,A,I,P,YB]
     ·linarith only[E,O,h.q.he.2,N,F,j,S,M,x,g,W,d,B,A,I,P,YF]
   ·obtain ⟨o,V,P,_⟩:=uiO (extra) A (by decide)
    rcases h.ubv high with ⟨R,U⟩|⟨R,U,YE,YD⟩|⟨R,U,YE,YD⟩|⟨R,U,YE,YD,YI⟩|⟨R,U,YE,YD,YI⟩
    ·linarith only[E,D,N,f,M,av,W,n,B,Q,l,K,A,J,I,P,R]
    ·rcases ubS h.q.hp (by decide) (85) with m|m
     ·linarith only[E,F,h.q.ha,f,M,x,g,W,d,n,Q,l,A,J,I,P,m]
     ·linarith only[E,D,N,f,M,x,g,W,n,B,K,A,J,I,P,U,m]
    ·linarith only[E,N,f,M,x,g,W,n,Q,high.w5,l,K,A,J,I,P,U]
    ·linarith only[E,D,N,f,M,x,g,W,n,B,l,K,A,J,I,P,U]
    ·linarith only[E,D,N,f,M,x,g,W,n,B,l,K,A,J,I,P,U]
   ·obtain ⟨o,V⟩:=ued (extra) A (by decide)
    rcases se K A with ⟨R,U⟩|R
    ·simp only at U
     linarith only[E,O,D,N,f,M,C,g,W,n,B,Q,l,K,A,V,U]
    ·linarith only[E,O,D,N,f,M,C,g,W,n,B,Q,l,K,J,V,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[O,D,F,j,f,S,M,C,av,W,B,Q,l,K,s,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[O,D,F,j,f,S,M,C,av,W,cm,B,Q,l,K,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[O,D,N,F,f,S,M,C,av,W,B,Q,l,K,s,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6185 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F6185 z:=by
 have h:=pay ⟨229767846,180279917,-276471664,59982684,196294102,-93669528,-88481149,-40651778,52564139,343631922,0,118713784,-52564009,4000000002,6860284,0,750157⟩ (1235357) ⟨by decide,by decide,by decide,cast76xa1028k0⟩
 dsimp only [F6185,holds,coords,R6185,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa40k0:EvenRules53 128 ⟨71768301,55442655,-76734023,25756310,18118014,-41662048,-25151322,4821241,6428441,66493290,0,-9642475,120,0,0,0,0⟩:=by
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
  rcases cost with K|K|K
  ·rcases h.vCases with F|⟨F,P,U,S,YD,x⟩
   ·rcases h.uCases with L|⟨L,s,YC,YB,YA⟩
    ·rcases h.ucJ with ⟨O,J⟩|⟨O,J⟩|⟨O,J,N,W⟩|⟨O,J,N,W⟩|⟨O,J,N,W⟩|⟨O,J,N,W⟩|⟨O,J,N,W⟩
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[B,C,I,h.q.hs,G,V,M,K,L,O,E]
      ·linarith only[B,A,C,G,m,Q,R,K,F,L,O,E]
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[B,C,I,h.q.hs,G,D,V,M,K,L,E]
      ·linarith only[B,A,C,G,m,D,Q,K,F,L,J,E]
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[A,K,J,N,E]
      ·linarith only[B,A,C,G,m,D,Q,R,K,F,L,E]
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[A,K,J,N,E]
      ·linarith only[B,A,C,G,m,D,Q,R,K,F,L,E]
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[A,K,J,N,E]
      ·linarith only[B,A,C,G,m,D,Q,R,K,F,L,E]
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[A,K,J,N,E]
      ·linarith only[B,A,G,D,Q,n,M,R,F,L,J,E]
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[A,K,J,N,E]
      ·linarith only[B,A,G,D,Q,n,M,R,F,L,J,E]
    ·linarith only[B,A,C,G,d,Q,j,R,K,F,L,s]
   ·linarith only[B,C,G,m,D,V,n,kz,K,F,x]
  ·rcases h.ucJ with ⟨F,P⟩|⟨F,P⟩|⟨F,P,U,S⟩|⟨F,P,U,S⟩|⟨F,P,U,S⟩|⟨F,P,U,S⟩|⟨F,P,U,S⟩
   ·linarith only[B,C,I,G,V,Q,j,M,R,hz.hw,K,F]
   ·linarith only[B,C,G,h.limit,un,f,l,Q,n,j,K,P]
   ·linarith only[B,g,C,I,G,f,V,Q,M,R,K,F]
   ·linarith only[B,g,C,I,G,f,V,Q,M,R,K,F]
   ·linarith only[B,g,C,I,G,f,V,Q,M,R,K,F]
   ·linarith only[B,C,I,G,f,V,Q,M,R,hz.hw,K,F]
   ·linarith only[B,C,I,G,f,V,Q,M,R,hz.hw,K,F]
  ·linarith only[B,A,C,G,m,f,d,V,n,o,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 C J hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,U,V,I,R,M,K,S,W,B,Q,L,m,j⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with D|D
  ·rcases h.vCases with A|⟨A,P,F,O,N,E⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.so,I,K,B,C,hw,A]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,B,C,J,D,A,F,E]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,I,M,B,L,C,J,hw,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with O|O
  ·rcases ubS h.q.hp (by decide) (51) with E|E
   ·rcases step53 i (0) with I|I
    ·rcases step53 e (0) with K|K
     ·linarith only[N,h.q.ha,Q,L,f,A,O,E,I,K]
     ·rcases h.cash67 with F|⟨F,g⟩
      ·linarith only[Q,M,L,W,V,s,f,A,la,O,E,K,F]
      ·rcases h.uCases with J|⟨J,YG,l,YF,YE⟩
       ·linarith only[Q,M,L,V,s,f,A,la,O,E,K,F,J]
       ·linarith only[h.q.he.2,N,Q,L,f,A,O,E,I,l]
    ·linarith only[N,Q,L,W,x,V,s,f,S,A,la,O,I]
   ·rcases h.bucket f with I|⟨I,n⟩|⟨I,n⟩|⟨I,n⟩
    ·rcases h.cash67 with K|⟨K,R⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
      ·linarith only[D,B,C,M,L,W,m,S,A,E,I,K,F]
      ·rcases step53 k (77) with J|J
       ·linarith only[D,B,N,Q,L,W,f,S,E,K,F,J]
       ·linarith only[D,C,M,L,W,f,S,O,E,K,F,J]
     ·rcases h.uCases with F|⟨F,g,d,YB,YA⟩
      ·rcases ubS h.modT (by decide) (0) with J|J
       ·linarith only[K,F,J]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
        ·linarith only[D,B,C,M,L,m,S,A,E,I,F,J,P]
        ·rcases step53 k (77) with U|U
         ·linarith only[D,B,N,Q,L,f,S,E,F,J,P,U]
         ·linarith only[D,C,M,L,f,S,O,E,F,J,P,U]
      ·rcases ubS h.q.hp (by decide) (52) with J|J
       ·linarith only[D,C,N,Q,L,uv,m,f,A,O,K,d,J]
       ·linarith only[D,B,C,M,L,uv,m,A,O,I,K,F,J]
    ·linarith only[N,Q,L,W,x,V,S,hw,A,la,O,I,n]
    ·linarith only[N,h.q.hv.2,h.q.ha,Q,L,hw,A,O,I]
    ·linarith only[N,h.q.hv.2,h.q.ha,Q,L,hw,A,O,I]
  ·rcases h.bucket f with E|⟨E,o⟩|⟨E,o⟩|⟨E,o⟩
   ·rcases h.cash67 with I|⟨I,n⟩
    ·rcases h.vCases with K|⟨K,R,YD,YI,YH,YC⟩
     ·rcases high.step66 (0) C B h.pay.pole.1 with F|F|F
      ·linarith only[D,B,M,W,V,S,high.w2,O,E,I,K,F]
      ·linarith only[D,B,C,M,W,V,A,j,O,E,I,K,F]
      ·linarith only[D,B,C,M,W,m,high.w5,j,O,E,I,K,F]
     ·linarith only[D,C,M,h.pay.pole.1,V,S,A,high.w2,O,E,K,R,YC]
    ·rcases h.fix with K|⟨K,R,YD⟩
     ·linarith only[I,K]
     ·rcases h.uCases with F|⟨F,g,d,YB,YA⟩
      ·rcases ubS h.q.hp (by decide) (42) with J|J
       ·linarith only[D,h.q.hv.2,h.q.ha,M,V,A,j,O,E,I,R,F,J]
       ·rcases ubS h.modT (by decide) (0) with P|P
        ·linarith only[I,F,P]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
         ·linarith only[D,B,C,M,m,A,O,E,R,F,J,P,U]
         ·linarith only[D,B,C,M,m,A,j,O,E,R,F,P,U]
      ·rcases ubS h.q.hp (by decide) (43) with J|J
       ·linarith only[D,M,um,m,S,A,j,O,E,I,R,d,J]
       ·linarith only[D,B,C,M,um,m,A,high.w5,O,E,I,R,J]
   ·linarith only[B,C,M,L,W,x,V,S,A,j,la,E,o]
   ·rcases ubS h.modT (by decide) (750) with I|I
    ·linarith only[B,C,M,L,W,x,V,s,S,A,j,la,E]
    ·rcases ubS h.modT (by decide) (1684) with K|K
     ·linarith only[B,C,M,L,x,V,s,S,A,j,la,E,I]
     ·linarith only[B,C,M,L,x,V,s,S,A,j,la,E,K]
   ·linarith only[B,C,M,L,W,x,V,s,S,A,j,la,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6205 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F6205 z:=by
 have h:=pay ⟨71768301,55442655,-76734023,25756310,18118014,-41662048,-25151322,4821241,6428441,66493290,0,-9642475,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xa40k0⟩⟩
 dsimp only [F6205,holds,coords,R6205,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76e182k3:JRulesB72 .e .psi 1024 ⟨2890143354,2890143354,-2837316061,586475202,1926948004,-2513423066,-440371027,0,4000000010,4000000010,51342310,743288458,-1058562203,4000000002,101170946,0,57632138⟩ 0 33797323:=by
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
  rcases cost with ⟨B,F,YK,x⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩
  ·have U:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uqn (mix) B (by decide) with ⟨YB,d,YG,YI⟩|⟨YB,d,YG,YI,YL⟩
   ·rcases ubS h.q.hp (by decide) (7) with O|O
    ·rcases ubS h.q.hp (by decide) (0) with Q|Q
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
      ·rcases h.ucJ with ⟨YC,o⟩|⟨YC,o⟩|⟨YC,o,l,YF⟩|⟨YC,o,l,YF⟩|⟨YC,o,l,YF⟩|⟨YC,o,l,YF⟩|⟨YC,o,l,YF⟩
       ·linarith only[A,C,I,D,h.q.hK,J,S,re,R,P,B,F,x,U,YC]
       ·rcases step53 i (0) with YH|YH
        ·linarith only[A,C,N,h.b0,h.bi,J,S,re,un,m,R,P,B,F,x,U]
        ·linarith only[A,C,D,N,J,S,g,ez,R,hz.hw,B,F,x,U,YH]
       ·linarith only[A,G,B,Q,o,l]
       ·linarith only[A,G,B,Q,o,l]
       ·linarith only[A,G,B,Q,o,l]
       ·linarith only[A,G,B,Q,o,l]
       ·linarith only[A,G,B,Q,o,l]
      ·linarith only[A,C,I,D,J,S,g,K,re,ya,R,P,B,F,x,U,j]
     ·linarith only[A,C,I,h.b0,h.so,J,S,g,m,R,P,B,F,x,U,Q]
    ·linarith only[A,C,M,I,h.b0,h.so,J,h.pay.floor,m,uv,ez,az,B,F,x,U,O]
   ·linarith only[A,C,I,S,g,un,ue,R,P,YE,B,F,x,YI,U]
  ·have U:-2048≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uhz (mix) B (by decide) with ⟨YB,d⟩|⟨YB,d,YG⟩
   ·rcases h.ucJ with ⟨O,n⟩|⟨O,n⟩|⟨O,n,YD,YA⟩|⟨O,n,YD,YA⟩|⟨O,n,YD,YA⟩|⟨O,n,YD,YA⟩|⟨O,n,YD,YA⟩
    ·linarith only[A,C,E,M,D,f,N,J,h.pay.floor,av,R,P,B,F,U,n]
    ·linarith only[A,C,E,G,I,J,K,m,rb,ez,R,B,F,U,O,n]
    ·linarith only[A,C,E,M,I,D,N,J,K,m,P,B,F,U,O,YA]
    ·linarith only[A,C,E,G,I,D,J,K,un,m,R,P,B,F,U,YA]
    ·linarith only[A,C,E,D,J,re,un,m,ue,yn,ya,P,B,F,U,YD,YA]
    ·rcases h.noGPay with Q|⟨Q,W⟩|Q
     ·linarith only[A,M,D,f,h.b0,h.so,az,hz.hw,B,Q]
     ·linarith only[A,O,Q]
     ·rcases h.zero67 with j|j|j|⟨j,YJ⟩|j|j|j
      ·linarith only[A,O,j]
      ·linarith only[A,n,j]
      ·linarith only[A,C,E,M,I,D,N,J,K,m,P,B,F,U,O,j]
      ·linarith only[A,C,E,D,N,J,K,re,un,m,ue,P,B,F,U,YJ]
      ·linarith only[A,C,E,M,I,D,N,J,m,P,B,F,U,O,YA,j]
      ·linarith only[A,C,E,D,N,J,K,re,un,m,ue,P,B,F,U,j]
      ·linarith only[A,C,E,M,I,D,N,J,K,m,P,B,F,U,O,j]
    ·linarith only[A,C,E,G,I,J,K,un,m,ez,R,P,B,F,U,YA]
   ·linarith only[A,C,E,M,D,um,m,rb,ez,R,P,B,F,d,U]
  ·have U:-4096≤yJ:=by clear * - jet B h;have:=h.cz;omega
   obtain ⟨YB,d⟩:=ugc (mix) B (by decide)
   rcases h.noGPay with O|⟨O,n⟩|O
   ·linarith only[A,M,D,f,h.b0,h.so,az,hz.hw,B,O]
   ·linarith only[A,C,E,M,D,f,N,J,h.pay.floor,av,R,P,B,F,U,n]
   ·rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩
    ·linarith only[A,C,E,M,D,f,N,J,av,R,P,B,F,U,O,W]
    ·linarith only[A,C,E,G,I,J,K,un,m,ez,R,B,F,U,O,W]
    ·linarith only[A,C,E,M,I,D,N,J,K,m,P,B,F,U,Q,V]
    ·linarith only[A,C,E,G,I,D,J,K,un,m,R,P,B,F,U,V]
    ·linarith only[A,C,E,D,N,J,un,m,ue,R,P,B,F,U,s,V]
    ·linarith only[A,C,E,G,I,J,K,un,m,ez,R,B,F,U,O,V]
    ·linarith only[A,C,E,G,I,J,K,un,m,ez,R,P,B,F,U,V]
  ·have U:-4096≤yJ:=by clear * - jet B h;have:=h.cz;omega
   obtain ⟨YB,d⟩:=ugT (mix) B (by decide)
   rcases h.noGPay with O|⟨O,n⟩|O
   ·linarith only[A,M,D,f,h.b0,h.so,az,hz.hw,B,O]
   ·linarith only[A,C,E,M,D,f,N,J,h.pay.floor,av,R,P,B,F,U,n]
   ·rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩|⟨Q,W,s,V⟩
    ·linarith only[A,C,E,M,D,f,N,J,av,R,P,B,F,U,O,W]
    ·linarith only[A,C,E,G,I,J,K,un,m,ez,R,B,F,U,O,W]
    ·linarith only[A,C,E,M,I,D,J,K,un,m,R,P,B,F,U,V]
    ·linarith only[A,C,E,G,I,D,J,K,un,m,R,P,B,F,U,V]
    ·linarith only[A,C,E,D,N,J,un,m,ue,R,P,B,F,U,s,V]
    ·linarith only[A,C,E,G,I,J,K,un,m,ez,R,B,F,U,O,V]
    ·linarith only[A,C,E,G,I,J,K,un,m,ez,R,P,B,F,U,V]
  ·have U:-4096≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uqo (mix) B (by decide) with ⟨YB,d,YG⟩|⟨YB,d,YG⟩|⟨YB,d⟩
   ·linarith only[A,C,E,G,I,J,S,m,uk,ez,kz,YE,B,F,U]
   ·linarith only[A,C,E,G,I,S,m,uk,ez,kz,YE,B,F,d,U]
   ·linarith only[A,C,E,G,I,J,S,m,uk,ez,kz,YE,F,YB,U]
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
  have R:-4096≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,P⟩|⟨C,D,P⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨K,M⟩|⟨K,M,f⟩
   ·rcases hf with J|J
    ·linarith only[A,F,E,h.q.hv.2,h.q.hK,O,B,h.pay.floor,V,x,S,Q,U,lf,D,R,J]
    ·linarith only[A,F,N,E,s,o,h.so,O,I,B,V,j,m,S,Q,C,D,R,J]
   ·rcases hf with J|J
    ·linarith only[A,F,N,E,o,h.so,O,I,n,W,S,Q,U,D,K,R,J]
    ·linarith only[A,F,N,E,s,o,h.so,O,I,B,V,j,m,S,Q,C,D,R,J]
  ·obtain ⟨K,M,f⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with J|J
   ·linarith only[A,F,N,E,o,h.so,O,I,n,W,S,Q,U,C,D,R,J]
   ·linarith only[A,F,N,E,s,o,h.so,O,I,B,V,j,m,S,Q,C,D,R,J]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨K,M,f⟩|⟨K,M⟩
   ·linarith only[A,E,o,O,I,n,W,S,Q,U,ef,gr,her,C,P,M,R]
   ·linarith only[A,F,E,O,B,h.pay.floor,W,V,S,Q,U,hw,gr,her,P,K,R]
  ·obtain ⟨K,M⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,F,E,O,B,h.pay.floor,W,V,S,Q,U,hw,gr,her,C,P,R]
  ·obtain ⟨K,M⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,F,E,O,B,h.pay.floor,W,V,S,Q,U,hw,gr,her,C,D,R]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩
   ·rcases nu with I|I
    ·linarith only[A,K,C,E,Q,P,O,B,F,S,m,W,f,U,hs,hL,wx0,wx1,N,I]
    ·linarith only[A,K,C,E,Q,P,O,B,n,S,U,j,hs,hL,wx0,wx1,N,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,E,h.q.hv.1,Q,P,O,B,F,m,W,f,U,hs,wx0,wx1,wx3,N,I]
    ·linarith only[A,K,C,E,Q,P,O,B,n,S,U,j,hs,wx0,wx1,wx3,N,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,E,Q,P,O,B,F,S,m,W,f,U,hs,wx0,wx1,wx3,N,I]
    ·linarith only[A,K,C,E,Q,P,O,B,n,S,U,j,hs,wx0,wx1,wx3,N,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,E,Q,P,O,B,F,x,o,W,f,j,hs,lmu,J,wx2,N,I]
    ·linarith only[A,K,C,E,h.q.hr,h.q.hs,O,B,S,d,hs,rv,J,wx0,wx2,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   have N:=rest3 (by omega)
   norm_num[urn,eSpec] at N
   rcases nu with V|V
   ·linarith only[A,C,E,h.q.hv.1,h.q.hs,Q,P,O,B,F,m,W,f,s,hs,lmu,J,y71,N,V]
   ·linarith only[A,C,E,h.q.hs,Q,P,O,B,S,o,s,hs,rv,lmu,J,y71,N,V]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YE⟩|⟨I,YE⟩|⟨I,YE⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,M,R,g⟩|⟨C,M,R⟩|⟨C,M,R⟩|⟨C,M⟩|⟨C,M,R,g⟩|⟨C,M,R⟩|⟨C,M,R,_⟩|⟨C,M⟩
   ·have V:-4096≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI,YO⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,F,h.q.hv.2,h.q.ha,o,x,hg,hw,B,C]
   ·have V:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,F,h.q.hv.2,h.q.ha,o,x,hg,hw,B,C]
   ·have V:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI⟩:=uqj (extra) C (by decide)
    linarith only[A,D,F,o,x,K,O,U,l,yn,ya,hg,m,hw,B,C,M,R,V]
   ·have V:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (460) with Q|Q
    ·linarith only[A,D,P,F,o,x,K,O,U,l,yn,ya,hg,m,B,C,M,V,Q]
    ·linarith only[A,D,P,E,N,o,x,K,O,s,l,m,B,I,C,M,V,Q]
   ·have V:-4096≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI,YO⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (409) with Q|Q
    ·linarith only[A,D,F,o,x,K,O,U,l,yn,ya,hg,m,B,C,M,g,V,Q]
    ·rcases h.ueM high with ⟨J,W⟩|J|⟨J,W,d,j⟩|⟨J,W,d,j⟩
     ·linarith only[A,D,E,N,o,x,K,O,l,m,B,I,C,M,g,V,Q,J]
     ·linarith only[A,D,E,N,K,O,s,l,m,B,I,C,M,g,V,Q,J]
     ·linarith only[A,D,E,N,o,x,K,O,s,hg,m,B,C,M,g,V,J,W]
     ·linarith only[A,D,h.q.he.2,F,o,x,K,h.pay.floor,s,hg,m,B,C,M,g,V,J,d]
   ·have V:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (358) with Q|Q
    ·rcases step53 i (0) with J|J
     ·linarith only[A,D,P,F,o,K,O,U,l,yn,ya,hg,B,la,C,R,V,Q,J]
     ·linarith only[A,D,P,F,o,x,K,O,s,l,yn,ya,hg,m,B,C,R,V,J]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·linarith only[A,D,P,E,N,K,O,s,l,ay,m,B,I,C,R,V,Q,J]
     ·linarith only[A,D,P,E,N,o,x,K,O,s,l,ya,hg,m,B,C,R,V,J]
   ·have V:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨Q,f⟩|⟨Q,f,YH,YA⟩|⟨Q,f,YH,YA⟩|⟨Q,f,YH,YA,YN⟩|⟨Q,f,YH,YA,YN⟩
    ·linarith only[A,D,E,K,h.pay.floor,l,yn,ya,m,B,S,lm,I,C,M,R,V,f]
    ·rcases ubS h.q.hp (by decide) (341) with J|J
     ·linarith only[A,D,F,K,s,yn,ya,m,B,S,I,C,M,R,V,Q,YA,J]
     ·rcases h.ueM high with ⟨n,YG⟩|n|⟨n,YG,YJ,YB⟩|⟨n,YG,YJ,YB⟩
      ·linarith only[A,Q,n]
      ·linarith only[A,D,E,N,K,s,m,B,I,C,M,R,V,Q,YA,J,n]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YF|YF
       ·linarith only[A,ay,YG,YF]
       ·rcases step53 p (3389) with YM|YM
        ·linarith only[A,D,N,K,s,m,B,I,C,M,R,V,Q,f,YH,J,YB]
        ·linarith only[A,D,N,K,s,ya,m,B,I,C,M,R,V,Q,f,J,YF,YM]
      ·linarith only[A,D,N,K,s,m,B,I,C,M,R,V,Q,f,YH,J,YB]
    ·rcases ubS h.q.hp (by decide) (341) with J|J
     ·linarith only[A,D,K,un,s,l,B,S,lm,I,C,M,R,V,f,YA,J]
     ·rcases h.ueM high with ⟨n,YG⟩|n|⟨n,YG,YJ,YB⟩|⟨n,YG,YJ,YB⟩
      ·linarith only[A,Q,n]
      ·linarith only[A,N,B,S,I,f,YH,J,n]
      ·linarith only[A,D,N,K,s,m,B,I,C,M,R,V,Q,f,J,YJ,YB]
      ·linarith only[A,D,N,K,s,m,S,YL,lm,I,C,M,R,V,Q,f,YB]
    ·linarith only[A,D,E,F,K,s,m,B,lm,I,C,M,R,V,Q,f,YA]
    ·rcases ubS h.q.hp (by decide) (341) with J|J
     ·linarith only[A,F,h.q.hv.2,hg,m,B,lm,f,J]
     ·linarith only[A,D,E,N,K,s,m,B,lm,I,C,M,R,V,Q,YA,J]
   ·have V:-4096≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC⟩:=ued (extra) C (by decide)
    rcases se I C with ⟨Q,f⟩|Q
    ·simp only at f
     rcases h.ubv high with ⟨J,W⟩|⟨J,W,d,j⟩|⟨J,W,d,j⟩|⟨J,W,d,j,YK⟩|⟨J,W,d,j,YK⟩
     ·linarith only[A,D,P,E,K,h.pay.floor,l,yn,ya,m,B,S,lm,I,C,f,V,W]
     ·linarith only[A,D,P,E,N,F,K,s,B,S,I,C,f,V,J,W,j]
     ·linarith only[A,D,P,N,K,s,m,S,YL,lm,I,C,f,V,J,W,j]
     ·linarith only[A,D,P,E,F,K,s,m,B,lm,I,C,f,V,J,W,j]
     ·rcases ubS h.q.hp (by decide) (342) with n|n
      ·linarith only[A,D,P,E,F,K,s,m,B,lm,I,C,f,V,J,W,j]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with YF|YF
       ·linarith only[A,E,ay,B,I,W,n,YF]
       ·linarith only[A,D,P,E,N,K,s,m,B,YL,I,C,f,V,J,j,n]
    ·rcases h.ubv high with ⟨J,W⟩|⟨J,W,d,j⟩|⟨J,W,d,j⟩|⟨J,W,d,j,YK⟩|⟨J,W,d,j,YK⟩
     ·linarith only[A,D,P,E,K,h.pay.floor,l,yn,ya,m,B,S,lm,I,M,Q,V,W]
     ·linarith only[A,D,P,E,N,F,K,s,B,S,I,M,Q,V,J,W,j]
     ·linarith only[A,D,P,N,K,s,m,S,YL,lm,I,M,Q,V,J,W,j]
     ·linarith only[A,D,P,E,F,K,s,m,B,lm,I,M,Q,V,J,W,j]
     ·linarith only[A,D,P,E,F,K,s,m,B,lm,I,M,Q,V,J,W,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   linarith only[A,P,E,N,F,o,x,K,O,U,l,yn,ya,B,S,I,YE,y,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   linarith only[A,P,E,N,F,o,x,K,O,U,l,yn,ya,cm,B,S,I,y,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,eSpec] at V
   linarith only[A,P,E,N,F,o,x,K,O,U,l,yn,ya,B,S,I,YE,y,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6219 (z:Site74) (J:ℚ) (b:J+4096≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 1024 d C E → 0≤d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6219 z:=by
 have h:=pay ⟨2890143354,2890143354,-2837316061,586475202,1926948004,-2513423066,-440371027,0,4000000010,4000000010,51342310,743288458,-1058562203,4000000002,101170946,0,57632138⟩ (0) (33797323) ⟨by decide,by decide,by decide,jet76e182k3⟩
 dsimp only [F6219,holds,coords,R6219,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (135189292:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa142k0:Rules53 .f 32 ⟨54964378,51799440,-49837925,17395962,23595301,-40991123,-11139159,0,5008467,62958924,0,6228040,-12524751,0,1513339,812897,134427⟩:=by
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
  rcases cost with ⟨E,B,I,G⟩|⟨E,B⟩|⟨tn71,B⟩
  ·rcases h.ucJ with ⟨F,K⟩|⟨F,K⟩|⟨F,K,N,Q⟩|⟨F,K,N,Q⟩|⟨F,K,N,Q⟩|⟨F,K,N,Q⟩|⟨F,K,N,Q⟩
   ·rcases ubS h.q.hp (by decide) (0) with P|P
    ·linarith only[D,C,A,O,h.so,V,S,M,E,B,I,G,F]
    ·linarith only[D,J,C,h.b0,h.so,W,S,E,B,I,G,F,P]
   ·rcases ubS h.q.hp (by decide) (0) with P|P
    ·linarith only[D,C,A,h.q.hs,O,V,R,M,E,B,I,G,F]
    ·linarith only[D,C,A,O,h.so,R,M,E,B,I,G,F,P]
   ·linarith only[D,J,C,A,O,R,M,E,B,I,G,F,K,N]
   ·linarith only[D,J,C,A,O,R,M,E,B,I,G,F,K,N]
   ·linarith only[D,J,C,A,O,R,M,E,B,I,G,F,K,N]
   ·linarith only[D,J,C,A,O,R,M,E,B,I,G,F,K,N]
   ·linarith only[D,J,C,A,O,R,M,E,B,I,G,F,K,N]
  ·linarith only[D,h.q.hL,h.q.hX,C,A,O,h.pay.pole.1,j,M,hz.hw,E,B]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   linarith only[D,h.q.hL,h.q.hX,J,C,h.b0,h.so,R,f,m,U,B,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 C D hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,P,I,F,N,V,J,O,Q,K,M,U,E,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside C hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.b0,h.so,h.pay.pole.1,J,E,C,D,gr,her,A]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,I,F,E,C,D,ef,gr,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,F⟩|⟨C,F,K,P⟩|⟨C,F,K,P⟩|⟨C,F,K⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (16) with R|R
     ·linarith only[I,h.q.he.2,o,O,N,B,f,V,W,Q,hk,hL,hX,C,F,E,R]
     ·linarith only[I,A,D,O,N,S,f,U,hk,hL,hX,J,C,F,E,R]
    ·linarith only[I,A,D,O,N,S,j,Q,U,hk,hL,hX,C,F,E]
   ·rcases nu with E|E
    ·linarith only[I,A,D,o,O,N,B,f,V,W,Q,hk,C,F,K,P,E]
    ·linarith only[I,A,D,O,N,S,j,Q,U,hk,C,F,K,P,E]
   ·rcases nu with E|E
    ·linarith only[I,A,D,o,O,N,B,f,V,W,Q,hk,C,F,K,P,E]
    ·linarith only[I,A,D,O,N,S,j,Q,U,hk,C,F,K,P,E]
   ·linarith only[I,A,D,h.q.hr,O,N,B,m,U,hk,J,C,F,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,D,h.q.hs,O,N,B,S,m,V,W,n,hk,lmu,xmu,J,y,C]
   ·linarith only[A,D,h.q.hr,O,N,B,m,n,hk,rv,lmu,xmu,J,y,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with M|⟨M,n⟩|⟨M,n⟩|⟨M,n⟩
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,D,K,f⟩|⟨B,D,K⟩|⟨B,D,K⟩|⟨B,D⟩|⟨B,D,K,f⟩|⟨B,D,K⟩|⟨B,D,K,_⟩|⟨B,D⟩
   ·linarith only[I,h.q.hv.2,h.q.ha,V,S,d,hw,A,B]
   ·linarith only[I,h.q.hv.2,h.q.ha,V,S,d,hw,A,B]
   ·linarith only[C,F,I,V,S,N,m,l,ya,d,j,hw,A,B,D,K]
   ·linarith only[C,R,F,J,E,I,V,S,N,m,l,ya,d,A,B,D]
   ·rcases ubS h.q.hp (by decide) (12) with O|O
    ·linarith only[C,I,V,S,N,m,l,ya,d,A,la,B,D,K,f,O]
    ·rcases step53 k (19) with P|P
     ·linarith only[C,I,V,S,o,m,j,A,M,B,D,K,f,O,P]
     ·rcases h.cash67 with x|⟨x,YD⟩
      ·linarith only[C,E,W,S,o,j,M,B,D,K,f,O,P,x]
      ·linarith only[C,E,V,S,m,j,A,M,B,D,K,f,O,P,x]
   ·rcases ubS h.q.hp (by decide) (11) with O|O
    ·rcases step53 e (0) with P|P
     ·linarith only[I,h.q.ha,V,S,d,j,A,B,O,P]
     ·linarith only[C,R,E,I,V,S,o,m,d,A,la,B,D,K,P]
    ·linarith only[C,R,J,E,V,S,o,m,j,A,M,B,D,K,O]
   ·rcases h.ubv high with ⟨O,U⟩|⟨O,U,s,YA⟩|⟨O,U,s,YA⟩|⟨O,U,s,YA,YC⟩|⟨O,U,s,YA,YC⟩
    ·linarith only[C,F,J,E,W,m,j,A,Q,g,M,B,D,K,O]
    ·rcases ubS h.q.hp (by decide) (10) with P|P
     ·linarith only[C,F,I,W,o,l,ya,d,A,Q,B,D,K,O,s,P]
     ·rcases step53 p (79) with x|x
      ·linarith only[C,F,E,W,o,j,A,M,B,D,K,O,U,s,P]
      ·linarith only[C,F,E,W,o,j,A,M,B,D,K,O,U,s,P]
    ·linarith only[C,F,E,W,o,A,Q,high.w5,g,M,B,D,K,O,U]
    ·rcases ubS h.q.hp (by decide) (11) with P|P
     ·linarith only[C,F,I,W,o,d,j,A,g,B,D,K,O,U,P]
     ·linarith only[C,F,J,E,W,o,j,high.w5,M,B,D,K,O,P]
    ·linarith only[C,F,J,E,W,o,j,A,g,M,B,D,K,O,U]
   ·rcases se M B with ⟨O,U⟩|O
    ·simp only at U
     rcases h.cash67 with P|⟨P,YE⟩
     ·linarith only[C,R,F,J,E,W,o,j,A,Q,g,M,B,U,P]
     ·linarith only[C,R,F,J,E,W,m,j,A,Q,g,M,B,U,P]
    ·linarith only[C,R,F,J,E,W,o,m,j,A,Q,g,M,D,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,F,J,E,I,V,S,N,m,l,ya,A,Q,M,n,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,F,J,E,I,V,S,N,m,l,ya,cm,A,Q,M,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with YB|YB
   ·linarith only[R,F,J,E,V,S,N,m,l,ya,A,Q,g,n,y,YB]
   ·linarith only[R,F,J,E,V,S,N,m,l,ya,cm,A,Q,g,y,YB]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6243 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F6243 z:=by
 have h:=pay ⟨54964378,51799440,-49837925,17395962,23595301,-40991123,-11139159,0,5008467,62958924,0,6228040,-12524751,0,1513339,812897,134427⟩ ⟨by decide,by decide,by decide,cast76xa142k0⟩
 dsimp only [F6243,holds,coords,R6243,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt478k4:Rules53 .p 32 ⟨925701,925701,20,-19069,158060,-138852,-19116,21270,23007,277764,34859,48174,-75159,481,4987,5444,6500⟩:=by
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
  rcases cost with ⟨E,D,K,Q⟩|⟨E,D,K,Q,YB⟩|⟨E,D⟩|⟨E,D,K⟩|⟨E,D⟩|⟨E,D,K⟩|⟨E,D,K⟩|⟨E,D⟩
  ·rcases h.cash67 with I|⟨I,x⟩
   ·rcases h.ucJ with ⟨M,O⟩|⟨M,O⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩
    ·linarith only[I,M]
    ·rcases h.neg hz with YA|⟨YA,YC⟩
     ·linarith only[C,N,B,d,h.q.hs,J,A,re,V,m,E,D,K,Q,I]
     ·linarith only[C,N,B,d,J,A,re,V,m,E,D,K,Q,I,YA]
    ·linarith only[C,R,N,B,J,A,V,m,W,E,D,K,Q,I,O,S]
    ·linarith only[C,R,N,B,J,A,V,m,W,E,D,K,Q,I,O,S]
    ·linarith only[C,R,N,B,J,A,V,m,W,E,D,K,Q,I,O,S]
    ·linarith only[C,N,B,J,A,V,W,f,o,E,D,K,Q,I,O,P]
    ·linarith only[C,B,h.b0,h.so,J,A,V,W,f,o,E,D,K,Q,I,O,P]
   ·linarith only[C,N,B,d,h.q.hs,J,A,un,m,n,E,D,K,Q,I]
  ·linarith only[C,N,B,d,h.q.hs,A,h.pay.pole.1,un,m,n,E,D,K,Q,YB]
  ·rcases h.noGPay with I|⟨I,x⟩|I
   ·rcases h.ucJ with ⟨M,O⟩|⟨M,O⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩|⟨M,O,S,P⟩
    ·linarith only[C,F,G,U,B,J,A,m,W,n,f,o,E,D,I,O]
    ·linarith only[C,F,G,B,j,J,A,l,V,W,g,E,D,I,M,O]
    ·linarith only[C,F,G,B,J,A,V,W,f,o,hz.hw,E,D,I,M,P]
    ·linarith only[C,F,G,B,j,d,J,l,V,W,g,E,D,I,M,P]
    ·linarith only[C,F,G,B,J,A,V,W,g,o,E,D,I,M,S,P]
    ·linarith only[C,F,G,B,j,J,A,l,V,W,g,E,D,I,M,P]
    ·linarith only[C,F,G,B,j,J,A,l,V,W,g,E,D,I,M,P]
   ·linarith only[C,F,G,U,B,J,A,h.pay.floor,m,W,n,f,o,E,D,x]
   ·rcases h.cash67 with M|⟨M,O⟩
    ·linarith only[C,F,G,U,B,J,A,h.pay.floor,V,W,f,o,E,D,I,M]
    ·linarith only[C,F,G,U,N,B,h.b0,h.so,J,A,un,W,f,o,E,D,O]
  ·linarith only[C,F,G,U,B,h.q.ha,A,h.pay.pole.1,h.pay.floor,V,m,n,f,E,D,K]
  ·linarith only[C,F,G,U,B,j,J,h.pay.floor,V,W,rb,n,f,o,E,D]
  ·linarith only[C,F,R,N,B,J,A,V,av,uk,m,W,s,E,D,K]
  ·linarith only[C,F,G,R,N,B,A,V,av,uk,m,W,s,E,D,K]
  ·rcases h.cash67 with I|⟨I,x⟩
   ·linarith only[C,F,G,R,N,B,h.q.hK,J,A,V,m,s,E,D,I]
   ·linarith only[C,F,G,R,N,B,J,A,av,uk,W,s,E,D,I,x]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·linarith only[h.q.hL,J,E,I,D,h.q.ha,h.q.hK,h.cz,C,h.pay.floor,N,Q,M,P,O,gr,A]
  ·linarith only[h.q.hL,J,E,I,D,h.b0,h.so,h.cz,C,N,Q,M,R,P,O,gr,A,F]
  ·rcases hf with K|K
   ·linarith only[J,E,I,D,h.b0,h.so,h.cz,C,N,Q,M,R,P,O,B,A,F,K]
   ·linarith only[J,E,I,D,h.b0,h.cz,C,N,Q,M,P,O,ef,gr,B,A,F,K]
  ·linarith only[h.q.hL,J,E,I,D,h.q.ha,h.cz,C,h.pay.floor,N,Q,M,P,hw,gr,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with O|O
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,K⟩|⟨I,K,N,Q⟩|⟨I,K,N,Q⟩|⟨I,K,N⟩
   ·rcases nu with F|F
    ·linarith only[J,C,D,B,V,P,A,E,U,R,S,hk,hs,hL,hX,I,K,F]
    ·linarith only[J,C,D,B,P,A,W,U,R,j,S,hk,hs,hL,hX,I,K,F]
   ·rcases nu with F|F
    ·linarith only[J,C,D,B,V,P,A,E,U,R,S,hk,hs,I,K,N,Q,F]
    ·linarith only[J,C,D,B,P,A,W,U,R,j,S,hk,hs,I,K,N,Q,F]
   ·rcases nu with F|F
    ·linarith only[J,C,D,B,V,P,A,E,U,R,S,hk,hs,I,K,N,Q,F]
    ·linarith only[J,C,D,B,P,A,W,U,R,j,S,hk,hs,I,K,N,Q,F]
   ·rcases nu with F|F
    ·linarith only[J,C,D,B,V,P,A,E,W,f,R,S,hk,hs,lmu,xmu,N,F]
    ·linarith only[J,C,D,B,h.q.hr,P,A,W,f,R,hk,hs,O,I,K,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[C,D,B,V,P,A,W,U,R,m,hk,hs,hX,lmu,xmu,O,y,I]
   ·linarith only[C,D,B,h.q.hr,h.q.hs,P,A,E,f,R,m,hk,lmu,xmu,O,y,I]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,U⟩|⟨E,U⟩|⟨E,U⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,I,O,YA⟩|⟨D,I,O⟩|⟨D,I,O⟩|⟨D,I⟩|⟨D,I,O,YA⟩|⟨D,I,O⟩|⟨D,I,O,_⟩|⟨D,I⟩
   ·linarith only[A,j,f,l,h.so,hg,hw,B,D]
   ·linarith only[A,j,f,l,h.so,hg,hw,B,D]
   ·linarith only[M,F,A,l,h.so,N,C,V,x,o,hg,ie,hw,B,la,D,I,O]
   ·linarith only[M,Q,F,J,K,A,f,l,N,C,V,x,o,hg,B,la,D,I]
   ·rcases ubS h.q.hp (by decide) (12) with P|P
    ·linarith only[M,h.q.he.2,A,f,l,N,C,V,x,o,hg,B,la,D,I,O,YA,P]
    ·rcases step53 e (0) with R|R
     ·linarith only[M,K,A,l,h.so,N,C,V,x,o,ie,B,E,D,I,O,YA,P]
     ·linarith only[M,K,A,N,C,V,x,o,ay,B,E,D,I,O,YA,P,R]
   ·rcases ubS h.q.hp (by decide) (11) with P|P
    ·rcases ubS h.q.hp (by decide) (10) with R|R
     ·linarith only[h.q.he.2,A,j,f,l,h.so,hg,B,D,R]
     ·rcases step53 e (0) with YE|YE
      ·linarith only[A,f,l,h.so,hg,ie,B,D,P,YE]
      ·linarith only[M,Q,K,A,l,h.so,N,C,V,x,o,B,E,D,I,O,R,YE]
    ·linarith only[M,Q,J,K,A,N,C,V,x,o,ay,B,E,D,I,O,P]
   ·rcases h.ubv high with ⟨P,n⟩|⟨P,n,YD,d⟩|⟨P,n,YD,d⟩|⟨P,n,YD,d,YI⟩|⟨P,n,YD,d,YI⟩
    ·rcases h.cash67 with R|⟨R,YB⟩
     ·linarith only[P,R]
     ·linarith only[M,F,J,K,A,N,h.pay.floor,un,ay,B,YG,s,E,D,I,O,YB]
    ·linarith only[M,F,K,A,N,V,o,B,s,E,D,I,O,P,n,YD,d]
    ·rcases h.ueM high with ⟨R,YB⟩|R|⟨R,YB,YH,YF⟩|⟨R,YB,YH,YF⟩
     ·linarith only[P,R]
     ·linarith only[M,F,h.q.he.2,N,V,o,B,W,s,E,D,I,O,P,n,d,R]
     ·linarith only[M,F,K,A,N,V,ay,B,E,D,I,O,P,n,YB,YH,YF]
     ·linarith only[M,F,j,N,C,h.pay.floor,V,ay,ie,B,YG,E,D,I,O,P,YF]
    ·linarith only[M,F,J,A,N,V,ay,ie,B,YG,s,E,D,I,O,P,d]
    ·linarith only[M,F,J,A,N,V,ay,ie,B,YG,s,E,D,I,O,P,d]
   ·rcases se E D with ⟨P,n⟩|P
    ·simp only at n
     linarith only[M,Q,F,A,j,N,h.pay.floor,V,x,o,ie,B,W,s,E,D,I]
    ·linarith only[M,Q,F,A,j,N,h.pay.floor,V,x,o,ie,B,W,s,E,I,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨S,m⟩|⟨S,m,YC,g⟩|⟨S,m,YC,g⟩|⟨S,m,YC,g,YJ⟩|⟨S,m,YC,g,YJ⟩
   ·linarith only[Q,F,J,K,A,N,C,x,o,B,W,s,E,U,y,S,m]
   ·linarith only[Q,F,J,K,A,N,C,V,o,ya,B,s,E,U,y,S,g]
   ·linarith only[Q,F,K,N,C,un,V,x,o,ya,B,s,E,U,y,m,g]
   ·linarith only[Q,F,J,K,A,N,C,V,ay,B,s,E,U,y,S,m,g]
   ·linarith only[Q,F,J,K,A,N,C,V,ay,B,s,E,U,y,S,m,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with S|⟨S,m,YC⟩|S
   ·linarith only[Q,F,J,K,A,f,l,N,C,V,x,o,cm,B,la,E,y,S]
   ·linarith only[J,K,A,f,N,C,V,x,o,cm,W,s,E,y,S,m,YC]
   ·linarith only[Q,F,A,N,C,h.pay.floor,V,x,o,cm,ie,B,W,s,E,y,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,F,J,K,A,N,C,h.pay.pole.1,h.pay.floor,V,x,o,cm,W,s,U,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6261 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F6261 z:=by
 have h:=pay ⟨925701,925701,20,-19069,158060,-138852,-19116,21270,23007,277764,34859,48174,-75159,481,4987,5444,6500⟩ ⟨by decide,by decide,by decide,cast76xt478k4⟩
 dsimp only [F6261,holds,coords,R6261,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
