import ProximityPrize.SubmissionBinaryLower.TailPayer47
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.BinPack10
import ProximityPrize.SubmissionBinaryLower.Z43Native
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
abbrev uhT (q:ℕ):=
 5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
theorem uqZ (window:ResidualWindow f):
  exceptionalCount f+3*(three f).card≤275570:=by
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 have h:=window.charge
 change (uc1.exceptions f).card+3*(three f).card<275571 at h
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
end
section
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low11:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681, elt 6318006798845402184, elt 9920348466408400594, elt 12386826283731707369, elt 2627256842609167987, elt 16505615542411941983, elt 2605943247650469149, elt 6281003321732852859, elt 92055202510182831, elt 14619036158785730155]
def high11:List BF64:=[elt 3192246520781038585, elt 17864900152441799813, elt 14091994952967955538, elt 6987629168795609943, elt 12373743710590356244, elt 15221013431744596438, elt 4674724511101453951, elt 6308770283568019696, 1]
private theorem uDJo:row21=plus low11 (shift 13 high11):=by decide +kernel
theorem uDdG:Ndom=linear emb low11+(linear emb high11)^(2^13):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJo,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def uAfK:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681, elt 7179661098989981142, elt 13098334499082311037, elt 7131592060274329169, elt 10622757118954112352, elt 4362168028343465801, elt 11881204701009199664, elt 5599274666667837466, elt 9064595368500042247]
private theorem uBZD:combine 4 (elt 1) (elt 14619036158785730155) low11 high11=uAfK ++ List.replicate 1 0:=by decide +kernel
private def uAfL:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 15526535663278394014, elt 12846947878731111144, elt 3307772428308648258, elt 16460166088609717798, elt 11895890235684532654, elt 290401210245329440, elt 8802313833108380097, elt 5480174212864869083]
private theorem uBZE:combine 3 (elt 1) (elt 9064595368500042247) uAfK high11=uAfL ++ List.replicate 1 0:=by decide +kernel
private def uAfQ:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 13464900217529948691, elt 4899915773880174821, elt 12624958830215859465, elt 4580625634950087243, elt 168473424481002232, elt 476796504490874707, elt 996981878153082032, elt 835953735020525392]
private theorem uBZO:combine 2 (elt 1) (elt 5480174212864869083) uAfL high11=uAfQ ++ List.replicate 1 0:=by decide +kernel
private def uAfR:List BF64:=[elt 15106501456131604877, elt 2786685842819050226, elt 13949584308572718770, elt 2207360296854670757, elt 11254363181736804036, elt 16354384934019031928, elt 3986835378320398110, elt 3941742463491903533, elt 8268243939243742230]
private theorem uBZP:combine 1 (elt 1) (elt 835953735020525392) uAfQ high11=uAfR ++ List.replicate 1 0:=by decide +kernel
private def uAFV:List BF64:=[elt 11355801711663747584, elt 18041252288120497410, elt 5831092967384508074, elt 15757878049136688642, elt 6244119078264164485, elt 9387970743520365931, elt 10306841589298459463, elt 14916993671587334623]
private theorem uBZQ:combine 0 (elt 1) (elt 8268243939243742230) uAfR high11=uAFV ++ List.replicate 1 0:=by decide +kernel
private def uAfS:List BF64:=[elt 3549210231908059658, elt 9059889672226503677, elt 6401377577312207669, elt 15968644189722187423, elt 7420268683243973569, elt 6444300155795304488, elt 12886566998458907260, elt 8843131573479987506]
private theorem uBZR:combine 1 (elt 2545173036145567679) (elt 1) high11 uAFV=uAfS ++ List.replicate 1 0:=by decide +kernel
private def uAFW:List BF64:=[elt 17515719262001172176, elt 15470821975463790786, elt 5097662665521466053, elt 2456477530035915434, elt 8612687904219608494, elt 7454997820459574748, elt 6898834533476189375]
private theorem uBZS:combine 0 (elt 14916993671587334623) (elt 8843131573479987506) uAfS uAFV=uAFW ++ List.replicate 1 0:=by decide +kernel
private def uAfT:List BF64:=[elt 9957084094098597799, elt 1883682198494453715, elt 7033958264079351319, elt 13489808159370082560, elt 13033953562606593967, elt 4098979148210248525, elt 9961719910539806926]
private theorem uBZT:combine 1 (elt 17875262084182868990) (elt 14916993671587334623) uAFV uAFW=uAfT ++ List.replicate 1 0:=by decide +kernel
private def uAFX:List BF64:=[elt 8112150201740414505, elt 14584455451912754011, elt 10779408241859566120, elt 7188048592112301805, elt 14454609676403995557, elt 8101910623157764714]
private theorem uBZU:combine 0 (elt 6898834533476189375) (elt 9961719910539806926) uAfT uAFW=uAFX ++ List.replicate 1 0:=by decide +kernel
private def uAfU:List BF64:=[elt 17483860830347457749, elt 4640486762087573728, elt 4205176038509099455, elt 11677109398144789050, elt 18370535608465539861, elt 15703238714910749202]
private theorem uBZV:combine 1 (elt 13985026220269724292) (elt 6898834533476189375) uAFW uAFX=uAfU ++ List.replicate 1 0:=by decide +kernel
private def uAFS:List BF64:=[elt 10322827375321950783, elt 11497807730032271950, elt 16551503918596139907, elt 15498155285661144429, elt 10434301888308470476]
private theorem uBZF:combine 0 (elt 8101910623157764714) (elt 15703238714910749202) uAfU uAFX=uAFS ++ List.replicate 1 0:=by decide +kernel
private def uAfM:List BF64:=[elt 4898345575028656568, elt 16305311953941050057, elt 10777677948377456213, elt 3421506176085286789, elt 14786151131577137913]
private theorem uBZG:combine 1 (elt 11403719108405618378) (elt 8101910623157764714) uAFX uAFS=uAfM ++ List.replicate 1 0:=by decide +kernel
private def uAFT:List BF64:=[elt 8393907718466870475, elt 10125253071739526239, elt 5724005445628835279, elt 5679965049880793261]
private theorem uBZH:combine 0 (elt 10434301888308470476) (elt 14786151131577137913) uAfM uAFS=uAFT ++ List.replicate 1 0:=by decide +kernel
private def uAfN:List BF64:=[elt 13164209223873318166, elt 4857585521547197835, elt 1855459581217538444, elt 15822317619619970842]
private theorem uBZI:combine 1 (elt 11695632056505358422) (elt 10434301888308470476) uAFS uAFT=uAfN ++ List.replicate 1 0:=by decide +kernel
private def uAFU:List BF64:=[elt 18038925635940206940, elt 9097691654654443653, elt 11060655827747270277]
private theorem uBZJ:combine 0 (elt 5679965049880793261) (elt 15822317619619970842) uAfN uAFT=uAFU ++ List.replicate 1 0:=by decide +kernel
private def uAfO:List BF64:=[elt 6620603728218143618, elt 164462480063971868, elt 13263789235133228358]
private theorem uBZK:combine 1 (elt 11285885713999211596) (elt 5679965049880793261) uAFT uAFU=uAfO ++ List.replicate 1 0:=by decide +kernel
private def uATi:List BF64:=[elt 9384045772855871696, elt 17386193825997911663]
private theorem uBZL:combine 0 (elt 11060655827747270277) (elt 13263789235133228358) uAfO uAFU=uATi ++ List.replicate 1 0:=by decide +kernel
private def uAfP:List BF64:=[elt 2649548183135904947, elt 13812450806482723348]
private theorem uBZM:combine 1 (elt 152827448699092643) (elt 11060655827747270277) uAFU uATi=uAfP ++ List.replicate 1 0:=by decide +kernel
private def uAwF:List BF64:=[elt 1612444959941692201]
private theorem uBZN:combine 0 (elt 17386193825997911663) (elt 13812450806482723348) uAfP uATi=uAwF ++ List.replicate 1 0:=by decide +kernel
theorem uCOT {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow11:leval ι low11 x=0) (xhigh11:leval ι high11 x=0):x=0:=by
 have xgcd11_0:=lcombine ι 4 1 (elt 1) (elt 14619036158785730155) uAfK uBZD xlow11 xhigh11
 have xgcd11_1:=lcombine ι 3 1 (elt 1) (elt 9064595368500042247) uAfL uBZE xgcd11_0 xhigh11
 have xgcd11_2:=lcombine ι 2 1 (elt 1) (elt 5480174212864869083) uAfQ uBZO xgcd11_1 xhigh11
 have xgcd11_3:=lcombine ι 1 1 (elt 1) (elt 835953735020525392) uAfR uBZP xgcd11_2 xhigh11
 have xgcd11_4:=lcombine ι 0 1 (elt 1) (elt 8268243939243742230) uAFV uBZQ xgcd11_3 xhigh11
 have xgcd11_5:=lcombine ι 1 1 (elt 2545173036145567679) (elt 1) uAfS uBZR xhigh11 xgcd11_4
 have xgcd11_6:=lcombine ι 0 1 (elt 14916993671587334623) (elt 8843131573479987506) uAFW uBZS xgcd11_5 xgcd11_4
 have xgcd11_7:=lcombine ι 1 1 (elt 17875262084182868990) (elt 14916993671587334623) uAfT uBZT xgcd11_4 xgcd11_6
 have xgcd11_8:=lcombine ι 0 1 (elt 6898834533476189375) (elt 9961719910539806926) uAFX uBZU xgcd11_7 xgcd11_6
 have xgcd11_9:=lcombine ι 1 1 (elt 13985026220269724292) (elt 6898834533476189375) uAfU uBZV xgcd11_6 xgcd11_8
 have xgcd11_10:=lcombine ι 0 1 (elt 8101910623157764714) (elt 15703238714910749202) uAFS uBZF xgcd11_9 xgcd11_8
 have xgcd11_11:=lcombine ι 1 1 (elt 11403719108405618378) (elt 8101910623157764714) uAfM uBZG xgcd11_8 xgcd11_10
 have xgcd11_12:=lcombine ι 0 1 (elt 10434301888308470476) (elt 14786151131577137913) uAFT uBZH xgcd11_11 xgcd11_10
 have xgcd11_13:=lcombine ι 1 1 (elt 11695632056505358422) (elt 10434301888308470476) uAfN uBZI xgcd11_10 xgcd11_12
 have xgcd11_14:=lcombine ι 0 1 (elt 5679965049880793261) (elt 15822317619619970842) uAFU uBZJ xgcd11_13 xgcd11_12
 have xgcd11_15:=lcombine ι 1 1 (elt 11285885713999211596) (elt 5679965049880793261) uAfO uBZK xgcd11_12 xgcd11_14
 have xgcd11_16:=lcombine ι 0 1 (elt 11060655827747270277) (elt 13263789235133228358) uATi uBZL xgcd11_15 xgcd11_14
 have xgcd11_17:=lcombine ι 1 1 (elt 152827448699092643) (elt 11060655827747270277) uAfP uBZM xgcd11_14 xgcd11_16
 have xgcd11_18:=lcombine ι 0 1 (elt 17386193825997911663) (elt 13812450806482723348) uAwF uBZN xgcd11_17 xgcd11_16
 have nz:ι (elt 1612444959941692201)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 1612444959941692201)*x+0=0 at xgcd11_18
 exact (mul_eq_zero.mp (by simpa using xgcd11_18:ι (elt 1612444959941692201)*x=0)).resolve_left nz
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
end
end
