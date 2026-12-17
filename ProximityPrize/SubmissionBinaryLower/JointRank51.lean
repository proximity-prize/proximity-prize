import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalFieldSplit1044
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6444Field ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "emb" => (algebraMap BF64 K)
variable {S:Source K} {p:K[X]}
noncomputable section

private def w6_512:Fin 5 ⊕ Fin 1 → List BF64:=
  Sum.elim ![[elt 7548012946397591874,elt 3146818054856677360,elt 3974376491732711629,elt 2119841691888023001,elt 2881572167551433817,elt 4805457762297204069],[elt 11381539782633061792,elt 10096189401647473398,elt 16298117534263507980,elt 10374229965228714499,elt 10299360081702070324,elt 12951619389264602387],[elt 13376285407316520654,elt 2490283002620467675,elt 2423464286201964986,elt 4111666300314412192,elt 14494214577158548744,elt 14930582903831405874],[elt 15897755270485650152,elt 3948281479700305625,elt 16747096104299577235,elt 35428644035635686,elt 7735767993066376809,elt 5807412761854251570],[elt 6831391775791181838,elt 9739100247080155765,elt 7626856923278150026,elt 8511696888656916651,elt 517971162337416757,elt 18033888041891604481]] ![[elt 4183763225015151051,elt 12507501737347223700,elt 16338232559713589772,elt 7300931363471704305,elt 1134002607058734183,elt 16105675902424709766]]

private theorem aff6_512 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=512) (sp:Sparse p):Cut S 256:=by
  have jd:=f.jd
  have top:=f.top
  apply affine_rank emb low6 high6 4 0 8 5 2 8 f ed sp
    (by omega) (by omega) (by omega) (by decide) w6_512
  · rintro (i|i) <;> fin_cases i <;> decide
  rintro (i|i) (t|t) <;> fin_cases i <;> fin_cases t <;> decide +kernel

private def w6_1024:Fin 4 ⊕ Fin 1 → List BF64:=
  Sum.elim ![[elt 15656358606252179861,elt 16579762868617339877,elt 13380612264882538244,elt 1454742492850622452,elt 1325986289381324026],[elt 16714071439672945630,elt 11235088256470092115,elt 7090465588589070131,elt 613129017641335376,elt 4859524220891027615],[elt 1488917444396962699,elt 8219367967707853069,elt 15411412266230436692,elt 17813510749271605830,elt 13680281299046119553],[elt 11520406650645148460,elt 7235978605341312565,elt 1173541786692941776,elt 863406753778714378,elt 17780418348857593035]] ![[elt 13236086554595669924,elt 16074664927088864708,elt 3101288186067323443,elt 7712670178082088654,elt 17559111414312254341]]

private theorem aff6_1024 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=1024) (sp:Sparse p):Cut S 512:=by
  have jd:=f.jd
  have top:=f.top
  apply affine_rank emb low6 high6 3 0 9 4 3 8 f ed sp
    (by omega) (by omega) (by omega) (by decide) w6_1024
  · rintro (i|i) <;> fin_cases i <;> decide
  rintro (i|i) (t|t) <;> fin_cases i <;> fin_cases t <;> decide +kernel

private def w6_2048:Fin 3 ⊕ Fin 1 → List BF64:=
  Sum.elim ![[elt 17472351826026619515,elt 10524617531020247460,elt 12147566709922695079,elt 12717964318744597042],[elt 8480844457255603104,elt 12873660781558930862,elt 5565313111114761664,elt 10883330001913133510],[elt 184910117987679413,elt 6341016005989114669,elt 619580263317425803,elt 9145842968723473985]] ![[elt 10791671675667486613,elt 15333871742774600047,elt 4559076489600499328,elt 13685908500578007561]]

private theorem aff6_2048 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=2048) (sp:Sparse p):Cut S 1024:=by
  have jd:=f.jd
  have top:=f.top
  apply affine_rank emb low6 high6 2 0 10 3 4 8 f ed sp
    (by omega) (by omega) (by omega) (by decide) w6_2048
  · rintro (i|i) <;> fin_cases i <;> decide
  rintro (i|i) (t|t) <;> fin_cases i <;> fin_cases t <;> decide +kernel

theorem bot6sp (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=512 ∨ S.U.natDegree=1024 ∨ S.U.natDegree=2048)
    (sp:Sparse p):Witness S ((S.U.natDegree+400)/2):=by
  apply f.witness
  rcases ys with ys|ys|ys
  · obtain ⟨r,hr,Q,hQ,d,z⟩:=aff6_512 f ed ys sp
    rw [ys]
    exact ⟨r,hr,Q,hQ,d.trans_le (Nat.mul_le_mul_right r (by decide)),z⟩
  · obtain ⟨r,hr,Q,hQ,d,z⟩:=aff6_1024 f ed ys sp
    rw [ys]
    exact ⟨r,hr,Q,hQ,d.trans_le (Nat.mul_le_mul_right r (by decide)),z⟩
  · obtain ⟨r,hr,Q,hQ,d,z⟩:=aff6_2048 f ed ys sp
    rw [ys]
    exact ⟨r,hr,Q,hQ,d.trans_le (Nat.mul_le_mul_right r (by decide)),z⟩

private def w7_256:Fin 5 ⊕ Fin 1 → List BF64:=
  Sum.elim ![[elt 12617108335321670847,elt 15465193740291713094,elt 4283859146143422925,elt 29669454731115363,elt 10482066370374825843,elt 1504125611749234771],[elt 10406685599629046762,elt 5424014760775627256,elt 8372412519412671763,elt 11030082387943002393,elt 9327391665974770126,elt 11317719196458960677],[elt 15165707604754094191,elt 8728636414998032245,elt 4364073420585263544,elt 17000247217403126228,elt 9547521252559926721,elt 3893309040441736919],[elt 1226070746593596318,elt 5459924679026209799,elt 14211565037229666802,elt 7128107475348665210,elt 5983710018219043832,elt 10757570907148293720],[elt 2436188824643650098,elt 9939053845790769166,elt 18204441718918327335,elt 10869897313610019675,elt 14409253206763300196,elt 683643144457513337]] ![[elt 10150962614960986678,elt 11016049083309457495,elt 2391697283319932814,elt 4923108536934869087,elt 3148588722593523660,elt 10913969944819468673]]

private theorem aff7_256 (f:Frame S 512 4096 (linear emb high7) (linear emb low7) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=256) (sp:Sparse p):Cut S 128:=by
  have jd:=f.jd
  have top:=f.top
  apply affine_rank emb low7 high7 4 0 7 5 1 9 f ed sp
    (by omega) (by omega) (by omega) (by decide) w7_256
  · rintro (i|i) <;> fin_cases i <;> decide
  rintro (i|i) (t|t) <;> fin_cases i <;> fin_cases t <;> decide +kernel

private def w7_512:Fin 4 ⊕ Fin 1 → List BF64:=
  Sum.elim ![[elt 17091003637073258646,elt 1763858052589787859,elt 9798976837298709460,elt 15838399256446101505,elt 17357183066261589976],[elt 6149424913987689108,elt 4986108744261117643,elt 14308697442293112486,elt 1420163078742905600,elt 15345043373637438907],[elt 2011618876544497895,elt 5992466199777084772,elt 11802228855824459584,elt 1337623297444600322,elt 16507348225761413576],[elt 4982913100650634009,elt 15946200752794834878,elt 9343646032269306384,elt 10333635743111297062,elt 8291309191991333079]] ![[elt 18192350210447259330,elt 15029538755189214955,elt 10814647153592956010,elt 4182699996395463248,elt 17373918671657022383]]

private theorem aff7_512 (f:Frame S 512 4096 (linear emb high7) (linear emb low7) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=512) (sp:Sparse p):Cut S 256:=by
  have jd:=f.jd
  have top:=f.top
  apply affine_rank emb low7 high7 3 0 8 4 1 9 f ed sp
    (by omega) (by omega) (by omega) (by decide) w7_512
  · rintro (i|i) <;> fin_cases i <;> decide
  rintro (i|i) (t|t) <;> fin_cases i <;> fin_cases t <;> decide +kernel

private def w7_1024:Fin 3 ⊕ Fin 1 → List BF64:=
  Sum.elim ![[elt 11107047794420275116,elt 5064435826967743991,elt 10971456304139303516,elt 6209872176676073947],[elt 3228399809238343418,elt 9428441884408206293,elt 12336246118941336536,elt 11449110652014866930],[elt 15376462546224101744,elt 3651469251322262601,elt 4373350453496715354,elt 295097773039967963]] ![[elt 9185324084601746998,elt 3127696526308397626,elt 7173522667312407156,elt 7828751119478142224]]

private theorem aff7_1024 (f:Frame S 512 4096 (linear emb high7) (linear emb low7) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=1024) (sp:Sparse p):Cut S 512:=by
  have jd:=f.jd
  have top:=f.top
  apply affine_rank emb low7 high7 2 0 9 3 2 9 f ed sp
    (by omega) (by omega) (by omega) (by decide) w7_1024
  · rintro (i|i) <;> fin_cases i <;> decide
  rintro (i|i) (t|t) <;> fin_cases i <;> fin_cases t <;> decide +kernel

private def w7_2048:Fin 2 ⊕ Fin 1 → List BF64:=
  Sum.elim ![[elt 1206160578020364558,elt 4899517262720694553,elt 6260681082775322468],[elt 8714940212537807838,elt 9818466349505301835,elt 16046110044412168280]] ![[elt 2023800515739758179,elt 16536757463962602793,elt 11913577884215217545]]

private theorem aff7_2048 (f:Frame S 512 4096 (linear emb high7) (linear emb low7) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=2048) (sp:Sparse p):Cut S 1024:=by
  have jd:=f.jd
  have top:=f.top
  apply affine_rank emb low7 high7 1 0 10 2 3 9 f ed sp
    (by omega) (by omega) (by omega) (by decide) w7_2048
  · rintro (i|i) <;> fin_cases i <;> decide
  rintro (i|i) (t|t) <;> fin_cases i <;> fin_cases t <;> decide +kernel

theorem bot7sp (f:Frame S 512 4096 (linear emb high7) (linear emb low7) p)
    (ed:S.e.natDegree=0) (ys:S.U.natDegree=256 ∨ S.U.natDegree=512 ∨ S.U.natDegree=1024 ∨ S.U.natDegree=2048)
    (sp:Sparse p):Witness S ((S.U.natDegree+200)/2):=by
  apply f.witness
  rcases ys with ys|ys|ys|ys
  · obtain ⟨r,hr,Q,hQ,d,z⟩:=aff7_256 f ed ys sp
    rw [ys]
    exact ⟨r,hr,Q,hQ,d.trans_le (Nat.mul_le_mul_right r (by decide)),z⟩
  · obtain ⟨r,hr,Q,hQ,d,z⟩:=aff7_512 f ed ys sp
    rw [ys]
    exact ⟨r,hr,Q,hQ,d.trans_le (Nat.mul_le_mul_right r (by decide)),z⟩
  · obtain ⟨r,hr,Q,hQ,d,z⟩:=aff7_1024 f ed ys sp
    rw [ys]
    exact ⟨r,hr,Q,hQ,d.trans_le (Nat.mul_le_mul_right r (by decide)),z⟩
  · obtain ⟨r,hr,Q,hQ,d,z⟩:=aff7_2048 f ed ys sp
    rw [ys]
    exact ⟨r,hr,Q,hQ,d.trans_le (Nat.mul_le_mul_right r (by decide)),z⟩

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
