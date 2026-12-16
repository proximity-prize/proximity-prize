import ProximityPrize.SubmissionLower.DynamicSizes

/- The original tariff is unchanged up to oldLastB. On each additional
state the third slot comes from the physical four-variable companion. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Koala6979.Solve12
noncomputable section
def oldLastB:ℕ → ℕ
  | 3 => 43
  | 4 => 41
  | 5 => 39
  | 6 => 37
  | 7 => 34
  | 8 => 32
  | 9 => 28
  | 10 => 24
  | 11 => 18
  | 12 => 12
  | _ => 0

def lastB:ℕ → ℕ
  | 3 => 44
  | 4 => 42
  | 5 => 40
  | 6 => 38
  | 7 => 36
  | 8 => 33
  | 9 => 30
  | 10 => 27
  | 11 => 21
  | 12 => 15
  | 13 => 7
  | _ => 0

def State (b j:ℕ):Prop:=
  (b = 0 ∧ j = 0) ∨ (3 ≤ j ∧ j ≤ 13 ∧ j ≤ 3*b ∧ b ≤ lastB j)

def price3:ℕ → ℕ
  | 1 => 8
  | 2 => 271443064392016
  | 3 => 446896152763509
  | 4 => 622121306500921
  | 5 => 797346535090088
  | 6 => 972571880635120
  | 7 => 1147797394596599
  | 8 => 1323023137791573
  | 9 => 1220681707936286
  | 10 => 1363491044296900
  | 11 => 1506300848480975
  | 12 => 1649111218731440
  | 13 => 1696456436614791
  | 14 => 1831668930146710
  | 15 => 1966882340612614
  | 16 => 2102096803681307
  | 17 => 2110221434888576
  | 18 => 2237764972360194
  | 19 => 2365310025579829
  | 20 => 2492856767642160
  | 21 => 2572056253225593
  | 22 => 2697255590847611
  | 23 => 2822457192735184
  | 24 => 2947661269408870
  | 25 => 3072868040745696
  | 26 => 3198077735979158
  | 27 => 3323290593699223
  | 28 => 3448506861852324
  | 29 => 3573726797741366
  | 30 => 3698950668025722
  | 31 => 3824178748721234
  | 32 => 3949411325200215
  | 33 => 4074648692191445
  | 34 => 4199891153780174
  | 35 => 4325139023408122
  | 36 => 4450392623873477
  | 37 => 4575652287330897
  | 38 => 4700918355291510
  | 39 => 4826191178622912
  | 40 => 4951471117549169
  | 41 => 5076758541650814
  | 42 => 5202053829864853
  | 43 => 5327357370484759
  | 44 => 4064828800244190
  | _ => 0

def price4:ℕ → ℕ
  | 2 => 976878677404314
  | 3 => 1897923835766761
  | 4 => 2559231529119866
  | 5 => 3220311320586532
  | 6 => 3881391229009064
  | 7 => 4542471305848043
  | 8 => 5203551611920517
  | 9 => 4783826745898417
  | 10 => 5323605089002262
  | 11 => 5863383899929568
  | 12 => 6403163276923264
  | 13 => 6575831669682925
  | 14 => 7087176267199739
  | 15 => 7598521781650539
  | 16 => 8109868348704127
  | 17 => 8135668555821297
  | 18 => 8618304023246519
  | 19 => 9100941006419757
  | 20 => 9583579678435692
  | 21 => 9882242446363272
  | 22 => 10356086494550880
  | 23 => 10829932807004043
  | 24 => 11303781594243319
  | 25 => 11777633076145735
  | 26 => 12251487481944788
  | 27 => 12725345050230443
  | 28 => 13199206028949134
  | 29 => 13673070675403766
  | 30 => 14146939256253712
  | 31 => 14620812047514815
  | 32 => 15094689334559386
  | 33 => 15568571412116206
  | 34 => 16042458584270525
  | 35 => 16516351164464063
  | 36 => 16990249475495009
  | 37 => 17464153849518020
  | 38 => 17938064628044223
  | 39 => 18411982161941215
  | 40 => 18885906811433062
  | 41 => 19359838946100298
  | 42 => 14767907691188454
  | _ => 0

def price5:ℕ → ℕ
  | 2 => 1493305571309655
  | 3 => 4743898012138055
  | 4 => 6606797902961995
  | 5 => 8209960361524235
  | 6 => 9812894960304148
  | 7 => 11415829727500508
  | 8 => 13018764723930363
  | 9 => 11938651265612466
  | 10 => 13249833173780917
  | 11 => 14561015549772830
  | 12 => 15872198491831132
  | 13 => 16280834956682331
  | 14 => 17523625293974238
  | 15 => 18766416548200130
  | 16 => 20009208855028812
  | 17 => 20064405437082258
  | 18 => 21238139016434329
  | 19 => 22411874111534417
  | 20 => 23585610895477202
  | 21 => 24310792865378425
  | 22 => 25463371534195870
  | 23 => 26615952467278870
  | 24 => 27768535875147983
  | 25 => 28921121977680236
  | 26 => 30073711004109126
  | 27 => 31226303193024618
  | 28 => 32378898792373146
  | 29 => 33531498059457615
  | 30 => 34684101260937398
  | 31 => 35836708672828338
  | 32 => 36989320580502746
  | 33 => 38141937278689403
  | 34 => 39294559071473559
  | 35 => 40447186272296934
  | 36 => 41599819203957716
  | 37 => 42752458198610564
  | 38 => 43905103597766604
  | 39 => 45057755752293434
  | 40 => 34362611225648272
  | _ => 0

def price6:ℕ → ℕ
  | 2 => 1583704724816706
  | 3 => 8441386338460440
  | 4 => 13403516870470734
  | 5 => 16814207372844218
  | 6 => 19965160485060112
  | 7 => 23115885788954261
  | 8 => 26266611322081907
  | 9 => 24037883469068982
  | 10 => 26619742121281325
  | 11 => 29201601241317130
  | 12 => 31783460927419323
  | 13 => 32570823819495137
  | 14 => 35019328792231420
  | 15 => 37467834681901689
  | 16 => 39916341624174746
  | 17 => 40014217890859462
  | 18 => 42328070268970116
  | 19 => 44641924162828786
  | 20 => 46955779745530154
  | 21 => 48384297792223622
  | 22 => 50656895105237021
  | 23 => 52929494682515974
  | 24 => 55202096734581041
  | 25 => 57474701481309248
  | 26 => 59747309151934091
  | 27 => 62019919985045537
  | 28 => 64292534228590019
  | 29 => 66565152139870442
  | 30 => 68837773985546178
  | 31 => 71110400041633072
  | 32 => 73383030593503433
  | 33 => 75655665935886044
  | 34 => 77928306372866154
  | 35 => 80200952217885482
  | 36 => 82473603793742219
  | 37 => 84746261432591020
  | 38 => 64599147156121234
  | _ => 0

def price7:ℕ → ℕ
  | 3 => 11090829620308019
  | 4 => 21677867345162164
  | 5 => 28571349175710408
  | 6 => 33913391018725953
  | 7 => 38995695523044490
  | 8 => 44077772279858331
  | 9 => 40204434453705979
  | 10 => 44378833503869186
  | 11 => 48553233021855855
  | 12 => 52727633105908913
  | 13 => 53951543981511189
  | 14 => 57913163981684211
  | 15 => 61874784898791219
  | 16 => 65836406868501015
  | 17 => 65959327866838809
  | 18 => 69706095079608100
  | 19 => 73452863808125406
  | 20 => 77199634225485411
  | 21 => 79506785160520756
  | 22 => 83187722024878483
  | 23 => 86868661153501766
  | 24 => 90549602756911161
  | 25 => 94230547054983696
  | 26 => 97911494276952868
  | 27 => 101592444661408642
  | 28 => 105273398456297453
  | 29 => 108954355918922204
  | 30 => 112635317315942270
  | 31 => 116316282923373492
  | 32 => 119997253026588182
  | 33 => 123678227920315121
  | 34 => 127359207908639559
  | 35 => 96972833008343223
  | 36 => 99776378315768522
  | _ => 0

def price8:ℕ → ℕ
  | 3 => 11851137956792022
  | 4 => 29550333835999534
  | 5 => 42702470448398665
  | 6 => 51997303696216015
  | 7 => 59740697007961245
  | 8 => 67224353041826518
  | 9 => 61135905323603308
  | 10 => 67297553553736572
  | 11 => 73459202251693297
  | 12 => 79620851515716412
  | 13 => 81361500713367831
  | 14 => 87213294440660313
  | 15 => 93065089084886779
  | 16 => 98916884781716035
  | 17 => 99053033470244247
  | 18 => 104591951952293094
  | 19 => 110130871950089958
  | 20 => 115669793636729518
  | 21 => 119073808244070637
  | 22 => 124516859920323766
  | 23 => 129959913860842450
  | 24 => 135402970276147247
  | 25 => 140846029386115185
  | 26 => 146289091419979759
  | 27 => 151732156616330935
  | 28 => 157175225223115147
  | 29 => 162618297497635300
  | 30 => 168061373706550768
  | 31 => 173504454125877391
  | 32 => 178947539040987483
  | 33 => 136001888514053430
  | _ => 0

def price9:ℕ → ℕ
  | 3 => 11909559616079949
  | 4 => 34888125891840245
  | 5 => 57271559851596984
  | 6 => 73309929741229350
  | 7 => 85490996317740515
  | 8 => 96120623018996610
  | 9 => 87177387601867606
  | 10 => 95735875577327205
  | 11 => 104294364020610265
  | 12 => 112852853029959714
  | 13 => 115185553628532117
  | 14 => 123319461565963863
  | 15 => 131453370420329595
  | 16 => 139587280327298115
  | 17 => 139719769648529272
  | 18 => 147424957617815681
  | 19 => 155130147102850105
  | 20 => 162835338276727227
  | 21 => 167563215408670630
  | 22 => 175137038940707320
  | 23 => 182710864737009565
  | 24 => 190284693008097923
  | 25 => 197858523973849421
  | 26 => 205432357863497555
  | 27 => 213006194915632292
  | 28 => 220580035378200065
  | 29 => 167040531799418577
  | 30 => 172863531753689465
  | _ => 0

def price10:ℕ → ℕ
  | 4 => 37406570829026611
  | 5 => 69969677935668535
  | 6 => 95902856328339716
  | 7 => 115327223189967113
  | 8 => 130894286799290358
  | 9 => 118646461565415996
  | 10 => 130026489611633484
  | 11 => 141406290148936242
  | 12 => 152786091252305388
  | 13 => 155781279071019775
  | 14 => 166604123484947678
  | 15 => 177426968815809565
  | 16 => 188249815199274242
  | 17 => 188356688079696054
  | 18 => 198617145537515115
  | 19 => 208877604511082191
  | 20 => 219138065173491966
  | 21 => 225425571750666777
  | 22 => 235513705965712272
  | 23 => 245601842445023322
  | 24 => 255689981399120485
  | 25 => 192437704064197404
  | 26 => 200229124094768468
  | 27 => 208020547287826135
  | _ => 0

def price11:ℕ → ℕ
  | 4 => 38166879165510614
  | 5 => 79192988222561269
  | 6 => 117454742521796048
  | 7 => 147288563313100559
  | 8 => 170613572634178336
  | 9 => 155623152799238979
  | 10 => 170474574447458292
  | 11 => 185115269187549389
  | 12 => 199755736516968682
  | 13 => 203478970115395213
  | 14 => 217412455055513248
  | 15 => 231345940912565268
  | 16 => 245279427822220078
  | 17 => 245333657172295441
  | 18 => 258553265903279329
  | 19 => 191682892008082137
  | 20 => 201931231220664385
  | 21 => 208669860422717418
  | _ => 0

def price12:ℕ → ℕ
  | 4 => 38225300824798541
  | 5 => 84530780278401980
  | 6 => 136185602845052063
  | 7 => 179041274265275550
  | 8 => 213305264726005828
  | 9 => 197324051076522989
  | 10 => 217147754183677896
  | 11 => 235714078441138352
  | 12 => 254069675888713519
  | 13 => 172852288564686553
  | 14 => 186431383060831079
  | 15 => 200010478473909590
  | _ => 0

def price13:ℕ → ℕ
  | 5 => 51146934902743787
  | 6 => 88940870323510090
  | 7 => 125020582790061239
  | _ => 0

def price (b j:ℕ):=match j with
  | 3 => price3 b
  | 4 => price4 b
  | 5 => price5 b
  | 6 => price6 b
  | 7 => price7 b
  | 8 => price8 b
  | 9 => price9 b
  | 10 => price10 b
  | 11 => price11 b
  | 12 => price12 b
  | 13 => price13 b
  | _ => 0

/-- Small bounded tests shared by the split and price comparisons. -/
def every (f:ℕ → Bool) (n:ℕ):Bool:=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun i h => h && f (i+1)) n

theorem every_spec {f:ℕ → Bool} {n i:ℕ} (h:every f n = true)
    (hi:i ≤ n):f i = true:=by
  induction n with
  | zero =>
    rw [show i = 0 by omega]
    exact h
  | succ n ih =>
    change (every f n && f (n+1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hi with he | hl
    · rw [he]
      exact h.2
    exact ih h.1 (Nat.le_of_lt_succ hl)

def joinTest (j k:ℕ):=
  every (fun b => every (fun a =>
    decide (j ≤ 3*b → k ≤ 3*a → b+a ≤ lastB (j+k) →
      price b j + price a k ≤ price (b+a) (j+k))) (lastB (j+k))) (lastB (j+k))

private theorem join_ok {j k:ℕ} (hj:3 ≤ j) (hk:3 ≤ k) (h:j+k ≤ 13) :
    joinTest j k = true:=by
  have hj' :j ≤ 10:=by omega
  have hk' :k ≤ 10:=by omega
  interval_cases j <;> interval_cases k <;> decide +kernel

theorem price_merge {b j a k:ℕ} (h₁:State b j) (h₂:State a k)
    (h₃:State (b+a) (j+k)):price b j + price a k ≤ price (b+a) (j+k):=by
  rcases h₁ with ⟨rfl,rfl⟩ | ⟨hj,_,hji,_⟩
  · simp only [show price 0 0 = 0 by rfl,zero_add,le_refl]
  rcases h₂ with ⟨rfl,rfl⟩ | ⟨hk,_,hki,_⟩
  · simp only [show price 0 0 = 0 by rfl,add_zero,le_refl]
  obtain ⟨_,hjk,_,hba⟩:=Or.resolve_left h₃ (by omega)
  have h:=join_ok hj hk hjk
  unfold joinTest at h
  have hinner:=every_spec (n:=lastB (j+k)) (i:=b) h (by omega)
  have check:=every_spec (n:=lastB (j+k)) (i:=a) hinner (by omega)
  have hc:j ≤ 3*b → k ≤ 3*a → b+a ≤ lastB (j+k) →
      price b j + price a k ≤ price (b+a) (j+k):=of_decide_eq_true check
  exact hc hji hki hba

theorem linear {b j:ℕ} (h:State b j) (hb:b = 1):8 ≤ price b j:=by
  rcases h with h | ⟨hj,_,hi,_⟩
  · omega
  rw [hb,show j = 3 by omega]
  decide

namespace Vol
open Part23 (Caps graphDirection firstCap graphCap lowerCap)
open Proof04 (Form axis p₄ p₅ q₅ combine₄ combine₅ subtractLast)
variable {s:ℕ}

abbrev ZForm (s:ℕ):=Caps s → ℤ
def ax (i:Fin s):ZForm s:=fun x => x i
def cutForm (a b:ZForm s) (n:ℕ):ZForm s:=fun x => a x - n*b x

def Eval (a:ZForm s) (A:Form s):= ∀ x,A x = (a x:ℝ)

theorem eval_ax (i:Fin s):Eval (ax i) (axis i):=by
  intro x
  change (x i:ℝ) = (((x i:ℕ):ℤ):ℝ)
  push_cast <;> rfl

variable {a b:ZForm s} {A B:Form s}

theorem Eval.cut (ha:Eval a A) (hb:Eval b B) (n:ℕ) :
    Eval (cutForm a b n) (A - n • B):=by
  intro x
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,
    ha x,hb x,cutForm]
  push_cast <;> rfl

theorem Eval.sub (ha:Eval a A) (hb:Eval b B) :
    Eval (cutForm a b 1) (A-B):=by
  simpa only [one_smul] using ha.cut hb 1

def p4 (v x y:Caps s) (a b:ZForm s):ℤ:=
  6*((a x*b y+a y*b x)*max (b v) 0^2+2*a v*max (b v) 0*b x*b y)

def p5 (v x y:Caps s) (a b:ZForm s):ℤ:=
  24*((a x*b y+a y*b x)*max (b v) 0^3+3*a v*max (b v) 0^2*b x*b y)

def q5 (v x y z:Caps s) (a b:ZForm s):ℤ:=
  24*((a x*b y*b z+a y*b x*b z+a z*b x*b y)*max (b v) 0^2+
    2*a v*max (b v) 0*b x*b y*b z)

def Represents (p:ZForm s → ZForm s → ℤ) (P:Form s → Form s → ℝ):=
  ∀ {a b:ZForm s} {A B:Form s},Eval a A → Eval b B → P A B = (p a b:ℝ)

private theorem pospart (z:ℤ): ((max z 0:ℤ):ℝ) = max (z:ℝ) 0:=by
  rcases le_total z 0 with h | h
  · rw [max_eq_right h,max_eq_right (show (z:ℝ) ≤ 0 by exact_mod_cast h)]
    simp
  · rw [max_eq_left h,max_eq_left (show 0 ≤ (z:ℝ) by exact_mod_cast h)]

theorem rep4 (v x y:Caps s):Represents (p4 v x y) (p₄ v x y):=by
  intro a b A B ha hb
  simp only [p₄,p4,ha v,ha x,ha y,hb v,hb x,hb y,Int.cast_mul,Int.cast_add,
    Int.cast_pow,pospart]
  <;> norm_num

theorem rep5 (v x y:Caps s):Represents (p5 v x y) (p₅ v x y):=by
  intro a b A B ha hb
  simp only [p₅,p5,ha v,ha x,ha y,hb v,hb x,hb y,Int.cast_mul,Int.cast_add,
    Int.cast_pow,pospart]
  <;> norm_num

theorem repThird (v x y z:Caps s):Represents (q5 v x y z) (q₅ v x y z):=by
  intro a b A B ha hb
  simp only [q₅,q5,ha v,ha x,ha y,ha z,hb v,hb x,hb y,hb z,Int.cast_mul,Int.cast_add,
    Int.cast_pow,pospart]
  <;> norm_num

def mix4 (p:ZForm s → ZForm s → ℤ) (a b:ZForm s):=
  24*p a b - 11*p b b + 18*p (cutForm b a 1) (cutForm b a 1) -
    9*p (cutForm b a 2) (cutForm b a 2) + 2*p (cutForm b a 3) (cutForm b a 3)

def mix5 (p:ZForm s → ZForm s → ℤ) (a b:ZForm s):=
  60*p a b - 25*p b b + 48*p (cutForm b a 1) (cutForm b a 1) -
    36*p (cutForm b a 2) (cutForm b a 2) + 16*p (cutForm b a 3) (cutForm b a 3) -
    3*p (cutForm b a 4) (cutForm b a 4)

variable {p:ZForm s → ZForm s → ℤ} {P:Form s → Form s → ℝ}

theorem Represents.four (h:Represents p P) (ha:Eval a A) (hb:Eval b B) :
    combine₄ P A B = (mix4 p a b:ℝ)/864:=by
  unfold combine₄ mix4
  rw [h ha hb,h hb hb,h (hb.sub ha) (hb.sub ha),
    h (hb.cut ha 2) (hb.cut ha 2),h (hb.cut ha 3) (hb.cut ha 3)]
  push_cast <;> rfl

theorem Represents.five (h:Represents p P) (ha:Eval a A) (hb:Eval b B) :
    combine₅ P A B = (mix5 p a b:ℝ)/34560:=by
  unfold combine₅ mix5
  rw [h ha hb,h hb hb,h (hb.sub ha) (hb.sub ha),
    h (hb.cut ha 2) (hb.cut ha 2),h (hb.cut ha 3) (hb.cut ha 3),
    h (hb.cut ha 4) (hb.cut ha 4)]
  push_cast <;> rfl

def last (p:ZForm 3 → ZForm 3 → ℤ):=
  mix5 p (ax 0) (ax 1) - mix5 p (cutForm (ax 0) (ax 2) 1) (cutForm (ax 1) (ax 2) 4)

theorem Represents.last_eq {p:ZForm 3 → ZForm 3 → ℤ} {P:Form 3 → Form 3 → ℝ}
    (h:Represents p P):subtractLast P = (last p:ℝ)/34560:=by
  unfold subtractLast last
  rw [h.five (eval_ax 0) (eval_ax 1),
    h.five ((eval_ax 0).sub (eval_ax 2)) ((eval_ax 1).cut (eval_ax 2) 4),← sub_div,Int.cast_sub]

def y (b j:ℕ):=mix4 (p4 (Proof04.direct b j) ![b,j] ![b-1,j-3]) (ax 0) (ax 1)
def z (b j:ℕ):=last (p5 (graphDirection b j) (firstCap b j) (graphCap b j))
def r (b j:ℕ):=last (q5 (graphDirection b j) (firstCap b j) (graphCap b j) lowerCap)
def dynamicR (b j:ℕ):=last (q5 (graphDirection b j) (firstCap b j) (graphCap b j) Proof04.Dynamic.cap)

theorem Y_eq (b j:ℕ):Proof04.Y b j = (y b j:ℝ)/864:=
  Represents.four (rep4 (Proof04.direct b j) ![b,j] ![b-1,j-3]) (eval_ax 0) (eval_ax 1)

theorem Z_eq (b j:ℕ):Proof04.Z b j = (z b j:ℝ)/34560:=
  Represents.last_eq (rep5 (graphDirection b j) (firstCap b j) (graphCap b j))

variable [regime87 : ContactRegime87]

theorem R_eq (b j:ℕ):Proof04.R₀ b j = (r b j:ℝ)/34560/contactOrder87:=by
  unfold Proof04.R₀ Proof04.pol5Third
  rw [Represents.last_eq (repThird (graphDirection b j) (firstCap b j) (graphCap b j) lowerCap)] <;> rfl

theorem dynamicR_eq (b j:ℕ):Proof04.Dynamic.rCost b j = (dynamicR b j:ℝ)/34560/contactOrder87:=by
  unfold Proof04.Dynamic.rCost Proof04.pol5Third
  rw [Represents.last_eq (repThird (graphDirection b j) (firstCap b j) (graphCap b j) Proof04.Dynamic.cap)] <;> rfl

def denominator:ℤ:=72646042916540488169079131304934018547712
def common (b j:ℕ):ℤ:=
  28321269404585651468685780175211012828990963712*((b:ℤ)^2-1)*(b:ℤ)^2 + 9584263834872674339839799946723109418041344000000*y b j
def first (b j:ℕ):ℤ:=
  common b j + 2734787717041663808298901909625384918417913600000*z b j
def second (b j:ℕ):ℤ:=
  common b j + 1895217475345867437446103348867660722995200000000*z b j + (if 21 ≤ b then 3389222463921770794748012803135600363478800 else if 17 ≤ b then 3454194212198844294574533795964455599760000 else if 13 ≤ b then 3666226222992300138549533080314952316263125 else if 9 ≤ b then 3876209770846356722685391787193298046640000 else 4771952513734977317446079038943855691120000)*r b j
def dynamicSecond (b j:ℕ):ℤ:=
  common b j + 1895217475345867437446103348867660722995200000000*z b j + (if 21 ≤ b then 3389222463921770794748012803135600363478800 else if 17 ≤ b then 3454194212198844294574533795964455599760000 else if 13 ≤ b then 3666226222992300138549533080314952316263125 else if 9 ≤ b then 3876209770846356722685391787193298046640000 else 4771952513734977317446079038943855691120000)*dynamicR b j
def third (b j:ℕ):ℤ:=
  common b j + 299702763511415211868372812013740812977305600000*z b j

def surcharge (_ : ℕ) : ℕ := 0

theorem surcharge_sub {i j:ℕ} (_h:i+j ≤ 13) :
    surcharge i + surcharge j ≤ surcharge (i+j):=by simp [surcharge]

theorem surcharge_le {j:ℕ} (_h:j ≤ 13) : surcharge j ≤ 0:=le_refl _

def test (b j:ℕ):=decide
  (first b j ≤ second b j ∧ third b j ≤ second b j ∧
    second b j < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1))

def row (j:ℕ):=
  every (fun b => if 2 ≤ b ∧ j ≤ 3*b then test b j else true) (oldLastB j)

set_option maxHeartbeats 6000000 in
theorem checked {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 13):row j = true:=by
  interval_cases j <;> decide +kernel

theorem numerator {b j:ℕ} (h:State b j) (hb:2 ≤ b) (ho:b ≤ oldLastB j) :
    first b j ≤ second b j ∧ third b j ≤ second b j ∧
      second b j < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1):=by
  rcases h with h | ⟨hj,hj',hi,hl⟩
  · omega
  have hc:=checked hj hj'
  unfold row at hc
  have htest:=every_spec hc ho
  change (if 2 ≤ b ∧ j ≤ 3*b then test b j else true) = true at htest
  rw [if_pos (And.intro hb hi)] at htest
  exact of_decide_eq_true htest

def dynamicTest (b j:ℕ):=decide
  (first b j ≤ dynamicSecond b j ∧ third b j ≤ dynamicSecond b j ∧
    dynamicSecond b j < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1))

def dynamicRow (j:ℕ):=
  every (fun b => if 2 ≤ b ∧ j ≤ 3*b ∧ oldLastB j < b then dynamicTest b j else true) (lastB j)

set_option maxHeartbeats 6000000 in
theorem dynamicChecked {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 13):dynamicRow j = true:=by
  interval_cases j <;> decide +kernel

theorem dynamicNumerator {b j:ℕ} (h:State b j) (hb:2 ≤ b) (hn:oldLastB j < b) :
    first b j ≤ dynamicSecond b j ∧ third b j ≤ dynamicSecond b j ∧
      dynamicSecond b j < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1):=by
  rcases h with h | ⟨hj,hj',hi,hl⟩
  · omega
  have hc:=dynamicChecked hj hj'
  unfold dynamicRow at hc
  have hdynamicTest:=every_spec hc hl
  change (if 2 ≤ b ∧ j ≤ 3*b ∧ oldLastB j < b then dynamicTest b j else true) = true at hdynamicTest
  rw [if_pos (And.intro hb (And.intro hi hn))] at hdynamicTest
  exact of_decide_eq_true hdynamicTest

def lam:ℝ:=262144*133500/179536
def rho:ℝ:= (262144-133499:ℝ)/(179536-133499)
def edge (b:ℕ):= ((b:ℝ)^2-1)*((b:ℝ)^2*(2*lam+1))
def singular (b j:ℕ):=3*lam^2*Proof04.Y b j
def g₁ (b j:ℕ):=Proof04.Z b j*73*(133500:ℝ)^2
def g₂ (b j:ℕ):=Proof04.R₀ b j*(133500+5625)*(133500+12525) +
    Proof04.Z b j*133500*(lam^2/5626)
def dynamicG₂ (b j:ℕ):=Proof04.Dynamic.rCost b j*(133500+5625)*(133500+12525) +
    Proof04.Z b j*133500*(lam^2/5626)
def g₃ (b j:ℕ):=8*(133500:ℝ)^2*Proof04.Z b j

theorem first_eq (b j:ℕ) :
    g₁ b j + singular b j + edge b = (first b j:ℝ)/(denominator:ℝ):=by
  unfold g₁ singular edge first common denominator lam
  rw [Y_eq,Z_eq]
  push_cast
  ring

theorem second_eq (b j:ℕ) (which : regime87.tier = tier88 ( b)) :
    g₂ b j + singular b j + edge b = (second b j:ℝ)/(denominator:ℝ):=by
  unfold g₂ singular edge second common denominator lam
  rw [Y_eq,Z_eq,R_eq]
  unfold contactOrder87
  rw [which]
  unfold tier88
  split_ifs <;> try omega
  all_goals norm_num <;> first | contradiction | (push_cast; ring)

theorem dynamicSecond_eq (b j:ℕ) (which : regime87.tier = tier88 ( b)) :
    dynamicG₂ b j + singular b j + edge b = (dynamicSecond b j:ℝ)/(denominator:ℝ):=by
  unfold dynamicG₂ singular edge dynamicSecond common denominator lam
  rw [Y_eq,Z_eq,dynamicR_eq]
  unfold contactOrder87
  rw [which]
  unfold tier88
  split_ifs <;> try omega
  all_goals norm_num <;> first | contradiction | (push_cast; ring)

theorem third_eq (b j:ℕ) :
    g₃ b j + singular b j + edge b = (third b j:ℝ)/(denominator:ℝ):=by
  unfold g₃ singular edge third common denominator lam
  rw [Y_eq,Z_eq]
  push_cast
  ring

theorem bound {b j:ℕ} (h:State b j) (hb:2 ≤ b) (ho:b ≤ oldLastB j) (which : regime87.tier = tier88 ( b)) :
    max (g₁ b j) (g₂ b j) + singular b j + edge b <
      (price b j:ℝ) + (surcharge j:ℝ) + 1 ∧
    edge b + singular b j + max (g₃ b j) (g₂ b j) <
      (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
  obtain ⟨h₁,h₃,hs⟩:=numerator h hb ho
  have pos:0 < (denominator:ℝ):=by unfold denominator; norm_num
  have coe (a:ℤ) (ha:a ≤ second b j) :
      (a:ℝ)/(denominator:ℝ) < (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
    rw [div_lt_iff₀ pos,mul_comm _ (denominator:ℝ)]
    exact_mod_cast ha.trans_lt hs
  have h₁' :=first_eq b j |>.trans_lt (coe _ h₁)
  have h₂' :=second_eq b j which |>.trans_lt (coe _ le_rfl)
  have h₃' :=third_eq b j |>.trans_lt (coe _ h₃)
  constructor
  · rcases le_total (g₁ b j) (g₂ b j) with he | he
    · rw [max_eq_right he]; exact h₂'
    · rw [max_eq_left he]; exact h₁'
  · rcases le_total (g₃ b j) (g₂ b j) with he | he
    · rw [max_eq_right he]
      linarith
    · rw [max_eq_left he]
      linarith

theorem dynamic_bound {b j:ℕ} (h:State b j) (hb:2 ≤ b) (hn:oldLastB j < b) (which : regime87.tier = tier88 ( b)) :
    max (g₁ b j) (dynamicG₂ b j) + singular b j + edge b <
      (price b j:ℝ) + (surcharge j:ℝ) + 1 ∧
    edge b + singular b j + max (g₃ b j) (dynamicG₂ b j) <
      (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
  obtain ⟨h₁,h₃,hs⟩:=dynamicNumerator h hb hn
  have pos:0 < (denominator:ℝ):=by unfold denominator; norm_num
  have coe (a:ℤ) (ha:a ≤ dynamicSecond b j) :
      (a:ℝ)/(denominator:ℝ) < (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
    rw [div_lt_iff₀ pos,mul_comm _ (denominator:ℝ)]
    exact_mod_cast ha.trans_lt hs
  have h₁' :=first_eq b j |>.trans_lt (coe _ h₁)
  have h₂' :=dynamicSecond_eq b j which |>.trans_lt (coe _ le_rfl)
  have h₃' :=third_eq b j |>.trans_lt (coe _ h₃)
  constructor
  · rcases le_total (g₁ b j) (dynamicG₂ b j) with he | he
    · rw [max_eq_right he]; exact h₂'
    · rw [max_eq_left he]; exact h₁'
  · rcases le_total (g₃ b j) (dynamicG₂ b j) with he | he
    · rw [max_eq_right he]
      linarith
    · rw [max_eq_left he]
      linarith

end Vol
end
end Koala6979.Solve12
