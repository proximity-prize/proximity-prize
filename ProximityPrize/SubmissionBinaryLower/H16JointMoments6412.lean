import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412JointH16Moments
open B6407TotalDegree
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
private theorem madd (w s a b : ℕ) : moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by unfold moments; rw [Finset.sum_range_add]
private theorem block_source_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem source_512 : moments 1048575 3164 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_source_0
private theorem block_source_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem source_1024 : moments 1048575 3164 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3164 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (512+d) := madd _ _ 512 512
    _ = _ := by rw [source_512,block_source_512]; rfl
private theorem block_source_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem source_1536 : moments 1048575 3164 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3164 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [source_1024,block_source_1024]; rfl
private theorem block_source_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem source_2048 : moments 1048575 3164 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3164 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [source_1536,block_source_1536]; rfl
private theorem block_source_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem source_2560 : moments 1048575 3164 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3164 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [source_2048,block_source_2048]; rfl
private theorem block_source_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem source_3072 : moments 1048575 3164 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3164 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [source_2560,block_source_2560]; rfl
private theorem block_source_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (3072+d))=(1615992, 5378166878, 5639408784569756, 18805345669718485871) := by decide +kernel
private theorem source_3584 : moments 1048575 3164 3584=(6336120, 15041842270, 15772492376898460, 42146903724647655535) := by
  calc
    _ = moments 1048575 3164 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [source_3072,block_source_3072]; rfl
private theorem block_source_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (3584+d))=(1620224, 6220849920, 6523025142074624, 25082267989187619840) := by decide +kernel
private theorem source_4096 : moments 1048575 3164 4096=(7956344, 21262692190, 22295517518973084, 67229171713835275375) := by
  calc
    _ = moments 1048575 3164 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [source_3584,block_source_3584]; rfl
private theorem block_source_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (4096+d))=(1620224, 7050404608, 7392875449044224, 32207210403988630528) := by decide +kernel
private theorem source_4608 : moments 1048575 3164 4608=(9576568, 28313096798, 29688392968017308, 99436382117823905903) := by
  calc
    _ = moments 1048575 3164 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [source_4096,block_source_4096]; rfl
private theorem block_source_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (4608+d))=(1620224, 7879959296, 8262725756013824, 40222879533126511616) := by decide +kernel
private theorem source_5120 : moments 1048575 3164 5120=(11196792, 36193056094, 37951118724031132, 139659261650950417519) := by
  calc
    _ = moments 1048575 3164 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [source_4608,block_source_4608]; rfl
private theorem block_source_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (5120+d))=(1620224, 8709513984, 9132576062983424, 49129275376601263104) := by decide +kernel
private theorem source_5632 : moments 1048575 3164 5632=(12817016, 44902570078, 47083694787014556, 188788537027551680623) := by
  calc
    _ = moments 1048575 3164 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [source_5120,block_source_5120]; rfl
private theorem block_source_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (5632+d))=(1620224, 9539068672, 10002426369953024, 58926397934412884992) := by decide +kernel
private theorem source_6144 : moments 1048575 3164 6144=(14437240, 54441638750, 57086121156967580, 247714934961964565615) := by
  calc
    _ = moments 1048575 3164 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [source_5632,block_source_5632]; rfl
private theorem block_source_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (6144+d))=(1620224, 10368623360, 10872276676922624, 69614247206561377280) := by decide +kernel
private theorem source_6656 : moments 1048575 3164 6656=(16057464, 64810262110, 67958397833890204, 317329182168525942895) := by
  calc
    _ = moments 1048575 3164 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [source_6144,block_source_6144]; rfl
private theorem block_source_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (6656+d))=(1620224, 11198178048, 11742126983892224, 81192823193046739968) := by decide +kernel
private theorem source_7168 : moments 1048575 3164 7168=(17677688, 76008440158, 79700524817782428, 398522005361572682863) := by
  calc
    _ = moments 1048575 3164 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [source_6656,block_source_6656]; rfl
private theorem block_source_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (7168+d))=(1620224, 12027732736, 12611977290861824, 93662125893868973056) := by decide +kernel
private theorem source_7680 : moments 1048575 3164 7680=(19297912, 88036172894, 92312502108644252, 492184131255441655919) := by
  calc
    _ = moments 1048575 3164 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [source_7168,block_source_7168]; rfl
private theorem block_source_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (7680+d))=(1620224, 12857287424, 13481827597831424, 107022155309028076544) := by decide +kernel
private theorem source_8192 : moments 1048575 3164 8192=(20918136, 100893460318, 105794329706475676, 599206286564469732463) := by
  calc
    _ = moments 1048575 3164 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [source_7680,block_source_7680]; rfl
private theorem block_source_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (8192+d))=(1620224, 13686842112, 14351677904801024, 121272911438524050432) := by decide +kernel
private theorem source_8704 : moments 1048575 3164 8704=(22538360, 114580302430, 120146007611276700, 720479198002993782895) := by
  calc
    _ = moments 1048575 3164 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [source_8192,block_source_8192]; rfl
private theorem block_source_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (8704+d))=(1620224, 14516396800, 15221528211770624, 136414394282356894720) := by decide +kernel
private theorem source_9216 : moments 1048575 3164 9216=(24158584, 129096699230, 135367535823047324, 856893592285350677615) := by
  calc
    _ = moments 1048575 3164 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [source_8704,block_source_8704]; rfl
private theorem block_source_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (9216+d))=(1620224, 15345951488, 16091378518740224, 152446603840526609408) := by decide +kernel
private theorem source_9728 : moments 1048575 3164 9728=(25778808, 144442650718, 151458914341787548, 1009340196125877287023) := by
  calc
    _ = moments 1048575 3164 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [source_9216,block_source_9216]; rfl
private theorem block_source_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (9728+d))=(1620224, 16175506176, 16961228825709824, 169369540113033194496) := by decide +kernel
private theorem source_10240 : moments 1048575 3164 10240=(27399032, 160618156894, 168420143167497372, 1178709736238910481519) := by
  calc
    _ = moments 1048575 3164 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [source_9728,block_source_9728]; rfl
private theorem block_source_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (10240+d))=(1620224, 17005060864, 17831079132679424, 187183203099876649984) := by decide +kernel
private theorem source_10752 : moments 1048575 3164 10752=(29019256, 177623217758, 186251222300176796, 1365892939338787131503) := by
  calc
    _ = moments 1048575 3164 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [source_10240,block_source_10240]; rfl
private theorem block_source_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (10752+d))=(1620224, 17834615552, 18700929439649024, 205887592801056975872) := by decide +kernel
private theorem source_11264 : moments 1048575 3164 11264=(30639480, 195457833310, 204952151739825820, 1571780532139844107375) := by
  calc
    _ = moments 1048575 3164 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [source_10752,block_source_10752]; rfl
private theorem block_source_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (11264+d))=(1620224, 18664170240, 19570779746618624, 225482709216574172160) := by decide +kernel
private theorem source_11776 : moments 1048575 3164 11776=(32259704, 214122003550, 224522931486444444, 1797263241356418279535) := by
  calc
    _ = moments 1048575 3164 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [source_11264,block_source_11264]; rfl
private theorem block_source_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (11776+d))=(1620224, 19493724928, 20440630053588224, 245968552346428238848) := by decide +kernel
private theorem source_12288 : moments 1048575 3164 12288=(33879928, 233615728478, 244963561540032668, 2043231793702846518383) := by
  calc
    _ = moments 1048575 3164 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [source_11776,block_source_11776]; rfl
private theorem block_source_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (12288+d))=(1620224, 20323279616, 21310480360557824, 267345122190619175936) := by decide +kernel
private theorem source_12800 : moments 1048575 3164 12800=(35500152, 253939008094, 266274041900590492, 2310576915893465694319) := by
  calc
    _ = moments 1048575 3164 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [source_12288,block_source_12288]; rfl
private theorem block_source_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (12800+d))=(1620224, 21152834304, 22180330667527424, 289612418749146983424) := by decide +kernel
private theorem source_13312 : moments 1048575 3164 13312=(37120376, 275091842398, 288454372568117916, 2600189334642612677743) := by
  calc
    _ = moments 1048575 3164 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [source_12800,block_source_12800]; rfl
private theorem block_source_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (13312+d))=(1620224, 21982388992, 23050180974497024, 312770442022011661312) := by decide +kernel
private theorem source_13824 : moments 1048575 3164 13824=(38740600, 297074231390, 311504553542614940, 2912959776664624339055) := by
  calc
    _ = moments 1048575 3164 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [source_13312,block_source_13312]; rfl
private theorem block_source_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (13824+d))=(1620224, 22811943680, 23920031281466624, 336819192009213209600) := by decide +kernel
private theorem source_14336 : moments 1048575 3164 14336=(40360824, 319886175070, 335424584824081564, 3249778968673837548655) := by
  calc
    _ = moments 1048575 3164 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [source_13824,block_source_13824]; rfl
private theorem block_source_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (14336+d))=(1620224, 23641498368, 24789881588436224, 361758668710751628288) := by decide +kernel
private theorem source_14848 : moments 1048575 3164 14848=(41981048, 343527673438, 360214466412517788, 3611537637384589176943) := by
  calc
    _ = moments 1048575 3164 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [source_14336,block_source_14336]; rfl
private theorem block_source_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (14848+d))=(1620224, 24471053056, 25659731895405824, 387588872126626917376) := by decide +kernel
private theorem source_15360 : moments 1048575 3164 15360=(43601272, 367998726494, 385874198307923612, 3999126509511216094319) := by
  calc
    _ = moments 1048575 3164 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [source_14848,block_source_14848]; rfl
private theorem block_source_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (15360+d))=(1620224, 25300607744, 26529582202375424, 414309802256839076864) := by decide +kernel
private theorem source_15872 : moments 1048575 3164 15872=(45221496, 393299334238, 412403780510299036, 4413436311768055171183) := by
  calc
    _ = moments 1048575 3164 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [source_15360,block_source_15360]; rfl
private theorem block_source_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (15872+d))=(1620224, 26130162432, 27399432509345024, 441921459101388106752) := by decide +kernel
private theorem source_16384 : moments 1048575 3164 16384=(46841720, 419429496670, 439803213019644060, 4855357770869443277935) := by
  calc
    _ = moments 1048575 3164 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [source_15872,block_source_15872]; rfl
private theorem block_source_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (16384+d))=(1620224, 26959717120, 28269282816314624, 470423842660274007040) := by decide +kernel
private theorem source_16896 : moments 1048575 3164 16896=(48461944, 446389213790, 468072495835958684, 5325781613529717284975) := by
  calc
    _ = moments 1048575 3164 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [source_16384,block_source_16384]; rfl
private theorem block_source_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (16896+d))=(1620224, 27789271808, 29139133123284224, 499816952933496777728) := by decide +kernel
private theorem source_17408 : moments 1048575 3164 17408=(50082168, 474178485598, 497211628959242908, 5825598566463214062703) := by
  calc
    _ = moments 1048575 3164 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [source_16896,block_source_16896]; rfl
private theorem block_source_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (17408+d))=(1620224, 28618826496, 30008983430253824, 530100789921056418816) := by decide +kernel
private theorem source_17920 : moments 1048575 3164 17920=(51702392, 502797312094, 527220612389496732, 6355699356384270481519) := by
  calc
    _ = moments 1048575 3164 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [source_17408,block_source_17408]; rfl
private theorem block_source_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (17920+d))=(1620224, 29448381184, 30878833737223424, 561275353622952930304) := by decide +kernel
private theorem source_18432 : moments 1048575 3164 18432=(53322616, 532245693278, 558099446126720156, 6916974710007223411823) := by
  calc
    _ = moments 1048575 3164 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [source_17920,block_source_17920]; rfl
private theorem block_source_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (18432+d))=(1620224, 30277935872, 31748684044193024, 593340644039186312192) := by decide +kernel
private theorem source_18944 : moments 1048575 3164 18944=(54942840, 562523629150, 589848130170913180, 7510315354046409724015) := by
  calc
    _ = moments 1048575 3164 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [source_18432,block_source_18432]; rfl
private theorem block_source_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (18944+d))=(1620224, 31107490560, 32618534351162624, 626296661169756564480) := by decide +kernel
private theorem source_19456 : moments 1048575 3164 19456=(56563064, 593631119710, 622466664522075804, 8136612015216166288495) := by
  calc
    _ = moments 1048575 3164 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [source_18944,block_source_18944]; rfl
private theorem block_source_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (19456+d))=(1620224, 31937045248, 33488384658132224, 660143405014663687168) := by decide +kernel
private theorem source_19968 : moments 1048575 3164 19968=(58183288, 625568164958, 655955049180208028, 8796755420230829975663) := by
  calc
    _ = moments 1048575 3164 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [source_19456,block_source_19456]; rfl
private theorem block_source_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (19968+d))=(1620224, 32766599936, 34358234965101824, 694880875573907680256) := by decide +kernel
private theorem source_20480 : moments 1048575 3164 20480=(59803512, 658334764894, 690313284145309852, 9491636295804737655919) := by
  calc
    _ = moments 1048575 3164 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [source_19968,block_source_19968]; rfl
private theorem block_source_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (20480+d))=(1620224, 33596154624, 35228085272071424, 730509072847488543744) := by decide +kernel
private theorem source_20992 : moments 1048575 3164 20992=(61423736, 691930919518, 725541369417381276, 10222145368652226199663) := by
  calc
    _ = moments 1048575 3164 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [source_20480,block_source_20480]; rfl
private theorem block_source_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (20992+d))=(1620224, 34425709312, 36097935579041024, 767027996835406277632) := by decide +kernel
private theorem source_21504 : moments 1048575 3164 21504=(63043960, 726356628830, 761639304996422300, 10989173365487632477295) := by
  calc
    _ = moments 1048575 3164 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [source_20992,block_source_20992]; rfl
private theorem block_source_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (21504+d))=(1620224, 35255264000, 36967785886010624, 804437647537660881920) := by decide +kernel
private theorem source_22016 : moments 1048575 3164 22016=(64664184, 761611892830, 798607090882432924, 11793611013025293359215) := by
  calc
    _ = moments 1048575 3164 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [source_21504,block_source_21504]; rfl
private theorem block_source_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (22016+d))=(1620224, 36084818688, 37837636192980224, 842738024954252356608) := by decide +kernel
private theorem source_22528 : moments 1048575 3164 22528=(66284408, 797696711518, 836444727075413148, 12636349037979545715823) := by
  calc
    _ = moments 1048575 3164 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [source_22016,block_source_22016]; rfl
private theorem block_source_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (22528+d))=(1620224, 36914373376, 38707486499949824, 881929129085180701696) := by decide +kernel
private theorem source_23040 : moments 1048575 3164 23040=(67904632, 834611084894, 875152213575362972, 13518278167064726417519) := by
  calc
    _ = moments 1048575 3164 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [source_22528,block_source_22528]; rfl
private theorem block_source_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (23040+d))=(1620224, 37743928064, 39577336806919424, 922010959930445917184) := by decide +kernel
private theorem source_23552 : moments 1048575 3164 23552=(69524856, 872355012958, 914729550382282396, 14440289126995172334703) := by
  calc
    _ = moments 1048575 3164 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [source_23040,block_source_23040]; rfl
private theorem block_source_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (23552+d))=(1620224, 38573482752, 40447187113889024, 962983517490048003072) := by decide +kernel
private theorem source_24064 : moments 1048575 3164 24064=(71145080, 910928495710, 955176737496171420, 15403272644485220337775) := by
  calc
    _ = moments 1048575 3164 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [source_23552,block_source_23552]; rfl
private theorem block_source_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (24064+d))=(1620224, 39403037440, 41317037420858624, 1004846801763986959360) := by decide +kernel
private theorem source_24576 : moments 1048575 3164 24576=(72765304, 950331533150, 996493774917030044, 16408119446249207297135) := by
  calc
    _ = moments 1048575 3164 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [source_24064,block_source_24064]; rfl
private theorem block_source_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (24576+d))=(1620224, 40232592128, 42186887727828224, 1047600812752262786048) := by decide +kernel
private theorem source_25088 : moments 1048575 3164 25088=(74385528, 990564125278, 1038680662644858268, 17455720259001470083183) := by
  calc
    _ = moments 1048575 3164 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [source_24576,block_source_24576]; rfl
private theorem block_source_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (25088+d))=(1620224, 41062146816, 43056738034797824, 1091245550454875483136) := by decide +kernel
private theorem source_25600 : moments 1048575 3164 25600=(76005752, 1031626272094, 1081737400679656092, 18546965809456345566319) := by
  calc
    _ = moments 1048575 3164 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [source_25088,block_source_25088]; rfl
private theorem block_source_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (25600+d))=(1620224, 41891701504, 43926588341767424, 1135781014871825050624) := by decide +kernel
private theorem source_26112 : moments 1048575 3164 26112=(77625976, 1073517973598, 1125663989021423516, 19682746824328170616943) := by
  calc
    _ = moments 1048575 3164 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [source_25600,block_source_25600]; rfl
private theorem block_source_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (26112+d))=(1620224, 42721256192, 44796438648737024, 1181207206003111488512) := by decide +kernel
private theorem source_26624 : moments 1048575 3164 26624=(79246200, 1116239229790, 1170460427670160540, 20863954030331282105455) := by
  calc
    _ = moments 1048575 3164 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [source_26112,block_source_26112]; rfl
private theorem block_source_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (26624+d))=(1620224, 43550810880, 45666288955706624, 1227524123848734796800) := by decide +kernel
private theorem source_27136 : moments 1048575 3164 27136=(80866424, 1159790040670, 1216126716625867164, 22091478154180016902255) := by
  calc
    _ = moments 1048575 3164 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [source_26624,block_source_26624]; rfl
private theorem block_source_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (27136+d))=(1620224, 44380365568, 46536139262676224, 1274731768408694975488) := by decide +kernel
private theorem source_27648 : moments 1048575 3164 27648=(82486648, 1204170406238, 1262662855888543388, 23366209922588711877743) := by
  calc
    _ = moments 1048575 3164 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [source_27136,block_source_27136]; rfl
private theorem block_source_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (27648+d))=(1620224, 45209920256, 47405989569645824, 1322830139682992024576) := by decide +kernel
private theorem source_28160 : moments 1048575 3164 28160=(84106872, 1249380326494, 1310068845458189212, 24689040062271703902319) := by
  calc
    _ = moments 1048575 3164 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [source_27648,block_source_27648]; rfl
private theorem block_source_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (28160+d))=(1620224, 46039474944, 48275839876615424, 1371819237671625944064) := by decide +kernel
private theorem source_28672 : moments 1048575 3164 28672=(85727096, 1295419801438, 1358344685334804636, 26060859299943329846383) := by
  calc
    _ = moments 1048575 3164 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [source_28160,block_source_28160]; rfl
private theorem block_source_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (28672+d))=(1620224, 46869029632, 49145690183585024, 1421699062374596733952) := by decide +kernel
private theorem source_29184 : moments 1048575 3164 29184=(87347320, 1342288831070, 1407490375518389660, 27482558362317926580335) := by
  calc
    _ = moments 1048575 3164 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [source_28672,block_source_28672]; rfl
private theorem block_source_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (29184+d))=(1620224, 47698584320, 50015540490554624, 1472469613791904394240) := by decide +kernel
private theorem source_29696 : moments 1048575 3164 29696=(88967544, 1389987415390, 1457505916008944284, 28955027976109830974575) := by
  calc
    _ = moments 1048575 3164 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [source_29184,block_source_29184]; rfl
private theorem block_source_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (29696+d))=(1620224, 48528139008, 50885390797524224, 1524130891923548924928) := by decide +kernel
private theorem source_30208 : moments 1048575 3164 30208=(90587768, 1438515554398, 1508391306806468508, 30479158868033379899503) := by
  calc
    _ = moments 1048575 3164 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [source_29696,block_source_29696]; rfl
private theorem block_source_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (30208+d))=(1620224, 49357693696, 51755241104493824, 1576682896769530326016) := by decide +kernel
private theorem source_30720 : moments 1048575 3164 30720=(92207992, 1487873248094, 1560146547910962332, 32055841764802910225519) := by
  calc
    _ = moments 1048575 3164 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [source_30208,block_source_30208]; rfl
private theorem block_source_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (30720+d))=(1620224, 50187248384, 52625091411463424, 1630125628329848597504) := by decide +kernel
private theorem source_31232 : moments 1048575 3164 31232=(93828216, 1538060496478, 1612771639322425756, 33685967393132758823023) := by
  calc
    _ = moments 1048575 3164 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [source_30720,block_source_30720]; rfl
private theorem block_source_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (31232+d))=(1620224, 51016803072, 53494941718433024, 1684459086604503739392) := by decide +kernel
private theorem source_31744 : moments 1048575 3164 31744=(95448440, 1589077299550, 1666266581040858780, 35370426479737262562415) := by
  calc
    _ = moments 1048575 3164 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [source_31232,block_source_31232]; rfl
private theorem block_source_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (31744+d))=(1620224, 51846357760, 54364792025402624, 1739683271593495751680) := by decide +kernel
private theorem source_32256 : moments 1048575 3164 32256=(97068664, 1640923657310, 1720631373066261404, 37110109751330758314095) := by
  calc
    _ = moments 1048575 3164 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [source_31744,block_source_31744]; rfl
private theorem block_source_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (32256+d))=(1620224, 52675912448, 55234642332372224, 1795798183296824634368) := by decide +kernel
private theorem source_32768 : moments 1048575 3164 32768=(98688888, 1693599569758, 1775866015398633628, 38905907934627582948463) := by
  calc
    _ = moments 1048575 3164 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [source_32256,block_source_32256]; rfl
private theorem block_source_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (32768+d))=(1620224, 53505467136, 56104492639341824, 1852803821714490387456) := by decide +kernel
private theorem source_33280 : moments 1048575 3164 33280=(100309112, 1747105036894, 1831970508037975452, 40758711756342073335919) := by
  calc
    _ = moments 1048575 3164 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [source_32768,block_source_32768]; rfl
private theorem block_source_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (33280+d))=(1620224, 54335021824, 56974342946311424, 1910700186846493010944) := by decide +kernel
private theorem source_33792 : moments 1048575 3164 33792=(101929336, 1801440058718, 1888944850984286876, 42669411943188566346863) := by
  calc
    _ = moments 1048575 3164 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [source_33280,block_source_33280]; rfl
private theorem block_source_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (33792+d))=(1620224, 55164576512, 57844193253281024, 1969487278692832504832) := by decide +kernel
private theorem source_34304 : moments 1048575 3164 34304=(103549560, 1856604635230, 1946789044237567900, 44638899221881398851695) := by
  calc
    _ = moments 1048575 3164 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [source_33792,block_source_33792]; rfl
private theorem block_source_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (34304+d))=(1620224, 55994131200, 58714043560250624, 2029165097253508869120) := by decide +kernel
private theorem source_34816 : moments 1048575 3164 34816=(105169784, 1912598766430, 2005503087797818524, 46668064319134907720815) := by
  calc
    _ = moments 1048575 3164 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [source_34304,block_source_34304]; rfl
private theorem block_source_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (34816+d))=(1620224, 56823685888, 59583893867220224, 2089733642528522103808) := by decide +kernel
private theorem source_35328 : moments 1048575 3164 35328=(106790008, 1969422452318, 2065086981665038748, 48757797961663429824623) := by
  calc
    _ = moments 1048575 3164 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [source_34816,block_source_34816]; rfl
private theorem block_source_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (35328+d))=(1620224, 57653240576, 60453744174189824, 2151192914517872208896) := by decide +kernel
private theorem source_35840 : moments 1048575 3164 35840=(108410232, 2027075692894, 2125540725839228572, 50908990876181302033519) := by
  calc
    _ = moments 1048575 3164 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [source_35328,block_source_35328]; rfl
private theorem block_source_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (35840+d))=(1620224, 58482795264, 61323594481159424, 2213542913221559184384) := by decide +kernel
private theorem source_36352 : moments 1048575 3164 36352=(110030456, 2085558488158, 2186864320320387996, 53122533789402861217903) := by
  calc
    _ = moments 1048575 3164 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [source_35840,block_source_35840]; rfl
private theorem block_source_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (36352+d))=(1620224, 59312349952, 62193444788129024, 2276783638639583030272) := by decide +kernel
private theorem source_36864 : moments 1048575 3164 36864=(111650680, 2144870838110, 2249057765108517020, 55399317428042444248175) := by
  calc
    _ = moments 1048575 3164 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [source_36352,block_source_36352]; rfl
private theorem block_source_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (36864+d))=(1620224, 60141904640, 63063295095098624, 2340915090771943746560) := by decide +kernel
private theorem source_37376 : moments 1048575 3164 37376=(113270904, 2205012742750, 2312121060203615644, 57740232518814387994735) := by
  calc
    _ = moments 1048575 3164 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [source_36864,block_source_36864]; rfl
private theorem block_source_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (37376+d))=(1620224, 60971459328, 63933145402068224, 2405937269618641333248) := by decide +kernel
private theorem source_37888 : moments 1048575 3164 37888=(114891128, 2265984202078, 2376054205605683868, 60146169788433029327983) := by
  calc
    _ = moments 1048575 3164 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [source_37376,block_source_37376]; rfl
private theorem block_source_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (37888+d))=(1620224, 61801014016, 64802995709037824, 2471850175179675790336) := by decide +kernel
private theorem source_38400 : moments 1048575 3164 38400=(116511352, 2327785216094, 2440857201314721692, 62618019963612705118319) := by
  calc
    _ = moments 1048575 3164 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [source_37888,block_source_37888]; rfl
private theorem block_source_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3164 (38400+d))=(1620224, 62630568704, 65672846016007424, 2538653807455047117824) := by decide +kernel
private theorem source_38912 : moments 1048575 3164 38912=(118131576, 2390415784798, 2506530047330729116, 65156673771067752236143) := by
  calc
    _ = moments 1048575 3164 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3164 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [source_38400,block_source_38400]; rfl
private theorem block_source_38912 : (∑ d∈Finset.range 373, momentsAt 1048575 3164 (38912+d))=(1180359, 46149676182, 48391394835506964, 1892021105125924556472) := by decide +kernel
theorem source_moments : moments 1048575 3164 39285=(119311935, 2436565460980, 2554921442166236080, 67048694876193676792615) := by
  calc
    _ = moments 1048575 3164 38912 + ∑ d∈Finset.range 373, momentsAt 1048575 3164 (38912+d) := madd _ _ 38912 373
    _ = _ := by rw [source_38912,block_source_38912]; rfl
private theorem block_cofactor_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem cofactor_512 : moments 1048575 3163 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_cofactor_0
private theorem block_cofactor_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem cofactor_1024 : moments 1048575 3163 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3163 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (512+d) := madd _ _ 512 512
    _ = _ := by rw [cofactor_512,block_cofactor_512]; rfl
private theorem block_cofactor_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem cofactor_1536 : moments 1048575 3163 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3163 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [cofactor_1024,block_cofactor_1024]; rfl
private theorem block_cofactor_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem cofactor_2048 : moments 1048575 3163 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3163 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [cofactor_1536,block_cofactor_1536]; rfl
private theorem block_cofactor_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem cofactor_2560 : moments 1048575 3163 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3163 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [cofactor_2048,block_cofactor_2048]; rfl
private theorem block_cofactor_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem cofactor_3072 : moments 1048575 3163 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3163 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [cofactor_2560,block_cofactor_2560]; rfl
private theorem block_cofactor_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (3072+d))=(1615572, 5376750218, 5637923311638926, 18800328695767546781) := by decide +kernel
private theorem cofactor_3584 : moments 1048575 3163 3584=(6335700, 15040425610, 15771006903967630, 42141886750696716445) := by
  calc
    _ = moments 1048575 3163 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [cofactor_3072,block_cofactor_3072]; rfl
private theorem block_cofactor_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (3584+d))=(1619712, 6218884352, 6520964098228736, 25074343913929367808) := by decide +kernel
private theorem cofactor_4096 : moments 1048575 3163 4096=(7955412, 21259309962, 22291971002196366, 67216230664626084253) := by
  calc
    _ = moments 1048575 3163 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [cofactor_3584,block_cofactor_3584]; rfl
private theorem block_cofactor_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (4096+d))=(1619712, 7048176896, 7390539527553536, 32197035081648759040) := by decide +kernel
private theorem cofactor_4608 : moments 1048575 3163 4608=(9575124, 28307486858, 29682510529749902, 99413265746274843293) := by
  calc
    _ = moments 1048575 3163 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [cofactor_4096,block_cofactor_4096]; rfl
private theorem block_cofactor_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (4608+d))=(1619712, 7877469440, 8260114956878336, 40210171488996745472) := by decide +kernel
private theorem cofactor_5120 : moments 1048575 3163 5120=(11194836, 36184956298, 37942625486628238, 139623437235271588765) := by
  calc
    _ = moments 1048575 3163 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [cofactor_4608,block_cofactor_4608]; rfl
private theorem block_cofactor_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (5120+d))=(1619712, 8706761984, 9129690386203136, 49113753135973327104) := by decide +kernel
private theorem cofactor_5632 : moments 1048575 3163 5632=(12814548, 44891718282, 47072315872831374, 188737190371244915869) := by
  calc
    _ = moments 1048575 3163 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [cofactor_5120,block_cofactor_5120]; rfl
private theorem block_cofactor_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (5632+d))=(1619712, 9536054528, 9999265815527936, 58907780022578503936) := by decide +kernel
private theorem cofactor_6144 : moments 1048575 3163 6144=(14434260, 54427772810, 57071581688359310, 247644970393823419805) := by
  calc
    _ = moments 1048575 3163 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [cofactor_5632,block_cofactor_5632]; rfl
private theorem block_cofactor_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (6144+d))=(1619712, 10365347072, 10868841244852736, 69592252148812275968) := by decide +kernel
private theorem cofactor_6656 : moments 1048575 3163 6656=(16053972, 64793119882, 67940422933212046, 317237222542635695773) := by
  calc
    _ = moments 1048575 3163 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [cofactor_6144,block_cofactor_6144]; rfl
private theorem block_cofactor_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (6656+d))=(1619712, 11194639616, 11738416674177536, 81167169514674643200) := by decide +kernel
private theorem cofactor_7168 : moments 1048575 3163 7168=(17673684, 75987759498, 79678839607389582, 398404392057310338973) := by
  calc
    _ = moments 1048575 3163 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [cofactor_6656,block_cofactor_6656]; rfl
private theorem block_cofactor_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (7168+d))=(1619712, 12023932160, 12607992103502336, 93632532120165605632) := by decide +kernel
private theorem cofactor_7680 : moments 1048575 3163 7680=(19293396, 88011691658, 92286831710891918, 492036924177475944605) := by
  calc
    _ = moments 1048575 3163 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [cofactor_7168,block_cofactor_7168]; rfl
private theorem block_cofactor_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (7680+d))=(1619712, 12853224704, 13477567532827136, 106988339965285163264) := by decide +kernel
private theorem cofactor_8192 : moments 1048575 3163 8192=(20913108, 100864916362, 105764399243719054, 599025264142761107869) := by
  calc
    _ = moments 1048575 3163 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [cofactor_7680,block_cofactor_7680]; rfl
private theorem block_cofactor_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (8192+d))=(1619712, 13682517248, 14347142962151936, 121234593050033316096) := by decide +kernel
private theorem cofactor_8704 : moments 1048575 3163 8704=(22532820, 114547433610, 120111542205870990, 720259857192794423965) := by
  calc
    _ = moments 1048575 3163 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [cofactor_8192,block_cofactor_8192]; rfl
private theorem block_cofactor_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (8704+d))=(1619712, 14511809792, 15216718391476736, 136371291374410064128) := by decide +kernel
private theorem cofactor_9216 : moments 1048575 3163 9216=(24152532, 129059243402, 135328260597347726, 856631148567204488093) := by
  calc
    _ = moments 1048575 3163 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [cofactor_8704,block_cofactor_8704]; rfl
private theorem block_cofactor_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (9216+d))=(1619712, 15341102336, 16086293820801536, 152398434938415407360) := by decide +kernel
private theorem cofactor_9728 : moments 1048575 3163 9728=(25772244, 144400345738, 151414554418149262, 1009029583505619895453) := by
  calc
    _ = moments 1048575 3163 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [cofactor_9216,block_cofactor_9216]; rfl
private theorem block_cofactor_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (9728+d))=(1619712, 16170394880, 16955869250126336, 169316023742049345792) := by decide +kernel
private theorem cofactor_10240 : moments 1048575 3163 10240=(27391956, 160570740618, 168370423668275598, 1178345607247669241245) := by
  calc
    _ = moments 1048575 3163 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [cofactor_9728,block_cofactor_9728]; rfl
private theorem block_cofactor_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (10240+d))=(1619712, 16999687424, 17825444679451136, 187124057785311879424) := by decide +kernel
private theorem cofactor_10752 : moments 1048575 3163 10752=(29011668, 177570428042, 186195868347726734, 1365469665032981120669) := by
  calc
    _ = moments 1048575 3163 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [cofactor_10240,block_cofactor_10240]; rfl
private theorem block_cofactor_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (10752+d))=(1619712, 17828979968, 18695020108775936, 205822537068203008256) := by decide +kernel
private theorem cofactor_11264 : moments 1048575 3163 11264=(30631380, 195399408010, 204890888456502670, 1571292202101184128925) := by
  calc
    _ = moments 1048575 3163 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [cofactor_10752,block_cofactor_10752]; rfl
private theorem block_cofactor_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (11264+d))=(1619712, 18658272512, 19564595538100736, 225411461590722732288) := by decide +kernel
private theorem cofactor_11776 : moments 1048575 3163 11776=(32251092, 214057680522, 224455483994603406, 1796703663691906861213) := by
  calc
    _ = moments 1048575 3163 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [cofactor_11264,block_cofactor_11264]; rfl
private theorem block_cofactor_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (11776+d))=(1619712, 19487565056, 20434170967425536, 245890831352871051520) := by decide +kernel
private theorem cofactor_12288 : moments 1048575 3163 12288=(33870804, 233545245578, 244889654962028942, 2042594495044777912733) := by
  calc
    _ = moments 1048575 3163 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [cofactor_11776,block_cofactor_11776]; rfl
private theorem block_cofactor_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (12288+d))=(1619712, 20316857600, 21303746396750336, 267260646354647965952) := by decide +kernel
private theorem cofactor_12800 : moments 1048575 3163 12800=(35490516, 253862103178, 266193401358779278, 2309855141399425878685) := by
  calc
    _ = moments 1048575 3163 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [cofactor_12288,block_cofactor_12288]; rfl
private theorem block_cofactor_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (12800+d))=(1619712, 21146150144, 22173321826075136, 289520906596053475584) := by decide +kernel
private theorem cofactor_13312 : moments 1048575 3163 13312=(37110228, 275008253322, 288366723184854414, 2599376047995479354269) := by
  calc
    _ = moments 1048575 3163 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [cofactor_12800,block_cofactor_12800]; rfl
private theorem block_cofactor_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (13312+d))=(1619712, 21975442688, 23042897255399936, 312671612077087580416) := by decide +kernel
private theorem cofactor_13824 : moments 1048575 3163 13824=(38729940, 296983696010, 311409620440254350, 2912047660072566934685) := by
  calc
    _ = moments 1048575 3163 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [cofactor_13312,block_cofactor_13312]; rfl
private theorem block_cofactor_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (13824+d))=(1619712, 22804735232, 23912472684724736, 336712762797750280448) := by decide +kernel
private theorem cofactor_14336 : moments 1048575 3163 14336=(40349652, 319788431242, 335322093124979086, 3248760422870317215133) := by
  calc
    _ = moments 1048575 3163 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [cofactor_13824,block_cofactor_13824]; rfl
private theorem block_cofactor_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (14336+d))=(1619712, 23634027776, 24782048114049536, 361644358758041575680) := by decide +kernel
private theorem cofactor_14848 : moments 1048575 3163 14848=(41969364, 343422459018, 360104141239028622, 3610404781628358790813) := by
  calc
    _ = moments 1048575 3163 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [cofactor_14336,block_cofactor_14336]; rfl
private theorem block_cofactor_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (14848+d))=(1619712, 24463320320, 25651623543374336, 387466399957961466112) := by decide +kernel
private theorem cofactor_15360 : moments 1048575 3163 15360=(43589076, 367885779338, 385755764782402958, 3997871181586320256925) := by
  calc
    _ = moments 1048575 3163 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [cofactor_14848,block_cofactor_14848]; rfl
private theorem block_cofactor_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (15360+d))=(1619712, 25292612864, 26521198972699136, 414178886397509951744) := by decide +kernel
private theorem cofactor_15872 : moments 1048575 3163 15872=(45208788, 393178392202, 412276963755102094, 4412050067983830208669) := by
  calc
    _ = moments 1048575 3163 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [cofactor_15360,block_cofactor_15360]; rfl
private theorem block_cofactor_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (15872+d))=(1619712, 26121905408, 27390774402023936, 441781818076687032576) := by decide +kernel
private theorem cofactor_16384 : moments 1048575 3163 16384=(46828500, 419300297610, 439667738157126030, 4853831886060517241245) := by
  calc
    _ = moments 1048575 3163 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [cofactor_15872,block_cofactor_15872]; rfl
private theorem block_cofactor_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (16384+d))=(1619712, 26951197952, 28260349831348736, 470275194995492708608) := by decide +kernel
private theorem cofactor_16896 : moments 1048575 3163 16896=(48448212, 446251495562, 467928087988474766, 5324107081056009949853) := by
  calc
    _ = moments 1048575 3163 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [cofactor_16384,block_cofactor_16384]; rfl
private theorem block_cofactor_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (16896+d))=(1619712, 27780490496, 29129925260673536, 499659017153926979840) := by decide +kernel
private theorem cofactor_17408 : moments 1048575 3163 17408=(50067924, 474031986058, 497058013249148302, 5823766098209936929693) := by
  calc
    _ = moments 1048575 3163 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [cofactor_16896,block_cofactor_16896]; rfl
private theorem block_cofactor_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (17408+d))=(1619712, 28609783040, 29999500689998336, 529933284551989846272) := by decide +kernel
private theorem cofactor_17920 : moments 1048575 3163 17920=(51687636, 502641769098, 527057513939146638, 6353699382761926775965) := by
  calc
    _ = moments 1048575 3163 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [cofactor_17408,block_cofactor_17408]; rfl
private theorem block_cofactor_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (17920+d))=(1619712, 29439075584, 30869076119323136, 561097997189681307904) := by decide +kernel
private theorem cofactor_18432 : moments 1048575 3163 18432=(53307348, 532080844682, 557926590058469774, 6914797379951608083869) := by
  calc
    _ = moments 1048575 3163 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [cofactor_17920,block_cofactor_17920]; rfl
private theorem block_cofactor_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (18432+d))=(1619712, 30268368128, 31738651548647936, 593153155067001364736) := by decide +kernel
private theorem cofactor_18944 : moments 1048575 3163 18944=(54927060, 562349212810, 589665241607117710, 7507950535018609448605) := by
  calc
    _ = moments 1048575 3163 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [cofactor_18432,block_cofactor_18432]; rfl
private theorem block_cofactor_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (18944+d))=(1619712, 31097660672, 32608226977972736, 626098758183950016768) := by decide +kernel
private theorem cofactor_19456 : moments 1048575 3163 19456=(56546772, 593446873482, 622273468585090446, 8134049293202559465373) := by
  calc
    _ = moments 1048575 3163 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [cofactor_18944,block_cofactor_18944]; rfl
private theorem block_cofactor_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (19456+d))=(1619712, 31926953216, 33477802407297536, 659934806540527264000) := by decide +kernel
private theorem cofactor_19968 : moments 1048575 3163 19968=(58166484, 625373826698, 655751270992387982, 8793984099743086729373) := by
  calc
    _ = moments 1048575 3163 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [cofactor_19456,block_cofactor_19456]; rfl
private theorem block_cofactor_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (19968+d))=(1619712, 32756245760, 34347377836622336, 694661300136733106432) := by decide +kernel
private theorem cofactor_20480 : moments 1048575 3163 20480=(59786196, 658130072458, 690098648829010318, 9488645399879819835805) := by
  calc
    _ = moments 1048575 3163 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [cofactor_19968,block_cofactor_19968]; rfl
private theorem block_cofactor_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (20480+d))=(1619712, 33585538304, 35216953265947136, 730278238972567544064) := by decide +kernel
private theorem cofactor_20992 : moments 1048575 3163 20992=(61405908, 691715610762, 725315602094957454, 10218923638852387379869) := by
  calc
    _ = moments 1048575 3163 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [cofactor_20480,block_cofactor_20480]; rfl
private theorem block_cofactor_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (20992+d))=(1619712, 34414830848, 36086528695271936, 766785623048030576896) := by decide +kernel
private theorem cofactor_21504 : moments 1048575 3163 21504=(63025620, 726130441610, 761402130790229390, 10985709261900417956765) := by
  calc
    _ = moments 1048575 3163 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [cofactor_20992,block_cofactor_20992]; rfl
private theorem block_cofactor_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (21504+d))=(1619712, 35244123392, 36956104124596736, 804183452363122204928) := by decide +kernel
private theorem cofactor_22016 : moments 1048575 3163 22016=(64645332, 761374565002, 798358234914826126, 11789892714263540161693) := by
  calc
    _ = moments 1048575 3163 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [cofactor_21504,block_cofactor_21504]; rfl
private theorem block_cofactor_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (22016+d))=(1619712, 36073415936, 37825679553921536, 842471726917842428160) := by decide +kernel
private theorem cofactor_22528 : moments 1048575 3163 22528=(66265044, 797447980938, 836183914468747662, 12632364441181382589853) := by
  calc
    _ = moments 1048575 3163 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [cofactor_22016,block_cofactor_22016]; rfl
private theorem block_cofactor_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (22528+d))=(1619712, 36902708480, 38695254983246336, 881650446712191246592) := by decide +kernel
private theorem cofactor_23040 : moments 1048575 3163 23040=(67884756, 834350689418, 874879169451993998, 13514014887893573836445) := by
  calc
    _ = moments 1048575 3163 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [cofactor_22528,block_cofactor_22528]; rfl
private theorem block_cofactor_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (23040+d))=(1619712, 37732001024, 39564830412571136, 921719611746168660224) := by decide +kernel
private theorem cofactor_23552 : moments 1048575 3163 23552=(69504468, 872082690442, 914443999864565134, 14435734499639742496669) := by
  calc
    _ = moments 1048575 3163 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [cofactor_23040,block_cofactor_23040]; rfl
private theorem block_cofactor_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (23552+d))=(1619712, 38561293568, 40434405841895936, 962679222019774669056) := by decide +kernel
private theorem cofactor_24064 : moments 1048575 3163 24064=(71124180, 910643984010, 954878405706461070, 15398413721659517165725) := by
  calc
    _ = moments 1048575 3163 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [cofactor_23552,block_cofactor_23552]; rfl
private theorem block_cofactor_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (24064+d))=(1619712, 39390586112, 41303981271220736, 1004529277533009273088) := by decide +kernel
private theorem cofactor_24576 : moments 1048575 3163 24576=(72743892, 950034570122, 996182386977681806, 16402942999192526438813) := by
  calc
    _ = moments 1048575 3163 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [cofactor_24064,block_cofactor_24064]; rfl
private theorem block_cofactor_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (24576+d))=(1619712, 40219878656, 42173556700545536, 1047269778285872472320) := by decide +kernel
private theorem cofactor_25088 : moments 1048575 3163 25088=(74363604, 990254448778, 1038355943678227342, 17450212777478398911133) := by
  calc
    _ = moments 1048575 3163 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [cofactor_24576,block_cofactor_24576]; rfl
private theorem block_cofactor_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (25088+d))=(1619712, 41049171200, 43043132129870336, 1090900724278364266752) := by decide +kernel
private theorem cofactor_25600 : moments 1048575 3163 25600=(75983316, 1031303619978, 1081399075808097678, 18541113501756763177885) := by
  calc
    _ = moments 1048575 3163 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [cofactor_25088,block_cofactor_25088]; rfl
private theorem block_cofactor_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (25600+d))=(1619712, 41878463744, 43912707559195136, 1135422115510484656384) := by decide +kernel
private theorem cofactor_26112 : moments 1048575 3163 26112=(77603028, 1073182083722, 1125311783367292814, 19676535617267247834269) := by
  calc
    _ = moments 1048575 3163 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [cofactor_25600,block_cofactor_25600]; rfl
private theorem block_cofactor_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (26112+d))=(1619712, 42707756288, 44782282988519936, 1180833951982233641216) := by decide +kernel
private theorem cofactor_26624 : moments 1048575 3163 26624=(79222740, 1115889840010, 1170094066355812750, 20857369569249481475485) := by
  calc
    _ = moments 1048575 3163 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [cofactor_26112,block_cofactor_26112]; rfl
private theorem block_cofactor_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (26624+d))=(1619712, 43537048832, 45651858417844736, 1227136233693611221248) := by decide +kernel
private theorem cofactor_27136 : moments 1048575 3163 27136=(80842452, 1159426888842, 1215745924773657486, 22084505802943092696733) := by
  calc
    _ = moments 1048575 3163 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [cofactor_26624,block_cofactor_26624]; rfl
private theorem block_cofactor_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (27136+d))=(1619712, 44366341376, 46521433847169536, 1274328960644617396480) := by decide +kernel
private theorem cofactor_27648 : moments 1048575 3163 27648=(82462164, 1203793230218, 1262267358620827022, 23358834763587710093213) := by
  calc
    _ = moments 1048575 3163 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [cofactor_27136,block_cofactor_27136]; rfl
private theorem block_cofactor_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (27648+d))=(1619712, 45195633920, 47391009276494336, 1322412132835252166912) := by decide +kernel
private theorem cofactor_28160 : moments 1048575 3163 28160=(84081876, 1248988864138, 1309658367897321358, 24681246896422962260125) := by
  calc
    _ = moments 1048575 3163 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [cofactor_27648,block_cofactor_27648]; rfl
private theorem block_cofactor_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (28160+d))=(1619712, 46024926464, 48260584705819136, 1371385750265515532544) := by decide +kernel
private theorem cofactor_28672 : moments 1048575 3163 28672=(85701588, 1295013790602, 1357918952603140494, 26052632646688477792669) := by
  calc
    _ = moments 1048575 3163 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [cofactor_28160,block_cofactor_28160]; rfl
private theorem block_cofactor_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (28672+d))=(1619712, 46854219008, 49130160135143936, 1421249812935407493376) := by decide +kernel
private theorem cofactor_29184 : moments 1048575 3163 29184=(87321300, 1341868009610, 1407049112738284430, 27473882459623885286045) := by
  calc
    _ = moments 1048575 3163 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [cofactor_28672,block_cofactor_28672]; rfl
private theorem block_cofactor_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (29184+d))=(1619712, 47683511552, 49999735564468736, 1472004320844928049408) := by decide +kernel
private theorem cofactor_29696 : moments 1048575 3163 29696=(88941012, 1389551521162, 1457048848302753166, 28945886780468813335453) := by
  calc
    _ = moments 1048575 3163 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [cofactor_29184,block_cofactor_29184]; rfl
private theorem block_cofactor_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (29696+d))=(1619712, 48512804096, 50869310993793536, 1523649273994077200640) := by decide +kernel
private theorem cofactor_30208 : moments 1048575 3163 30208=(90560724, 1438064325258, 1507918159296546702, 30469536054462890536093) := by
  calc
    _ = moments 1048575 3163 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [cofactor_29696,block_cofactor_29696]; rfl
private theorem block_cofactor_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (30208+d))=(1619712, 49342096640, 51738886423118336, 1576184672382854947072) := by decide +kernel
private theorem cofactor_30720 : moments 1048575 3163 30720=(92180436, 1487406421898, 1559657045719665038, 32045720726845745483165) := by
  calc
    _ = moments 1048575 3163 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [cofactor_30208,block_cofactor_30208]; rfl
private theorem block_cofactor_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (30720+d))=(1619712, 50171389184, 52608461852443136, 1629610516011261288704) := by decide +kernel
private theorem cofactor_31232 : moments 1048575 3163 31232=(93800148, 1537577811082, 1612265507572108174, 33675331242857006771869) := by
  calc
    _ = moments 1048575 3163 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [cofactor_30720,block_cofactor_30720]; rfl
private theorem block_cofactor_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (31232+d))=(1619712, 51000681728, 53478037281767936, 1683926804879296225536) := by decide +kernel
private theorem cofactor_31744 : moments 1048575 3163 31744=(95419860, 1588578492810, 1665743544853876110, 35359258047736302997405) := by
  calc
    _ = moments 1048575 3163 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [cofactor_31232,block_cofactor_31232]; rfl
private theorem block_cofactor_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (31744+d))=(1619712, 51829974272, 54347612711092736, 1739133538986959757568) := by decide +kernel
private theorem cofactor_32256 : moments 1048575 3163 32256=(97039572, 1640408467082, 1720091157564968846, 37098391586723262754973) := by
  calc
    _ = moments 1048575 3163 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [cofactor_31744,block_cofactor_31744]; rfl
private theorem block_cofactor_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (32256+d))=(1619712, 52659266816, 55217188140417536, 1795230718334251884800) := by decide +kernel
private theorem cofactor_32768 : moments 1048575 3163 32768=(98659284, 1693067733898, 1775308345705386382, 38893622305057514639773) := by
  calc
    _ = moments 1048575 3163 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [cofactor_32256,block_cofactor_32256]; rfl
private theorem block_cofactor_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (32768+d))=(1619712, 53488559360, 56086763569742336, 1852218342921172607232) := by decide +kernel
private theorem cofactor_33280 : moments 1048575 3163 33280=(100278996, 1746556293258, 1831395109275128718, 40745840647978687247005) := by
  calc
    _ = moments 1048575 3163 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [cofactor_32768,block_cofactor_32768]; rfl
private theorem block_cofactor_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (33280+d))=(1619712, 54317851904, 56956338999067136, 1910096412747721924864) := by decide +kernel
private theorem cofactor_33792 : moments 1048575 3163 33792=(101898708, 1800874145162, 1888351448274195854, 42655937060726409171869) := by
  calc
    _ = moments 1048575 3163 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [cofactor_33280,block_cofactor_33280]; rfl
private theorem block_cofactor_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (33792+d))=(1619712, 55147144448, 57825914428391936, 1968864927813899837696) := by decide +kernel
private theorem cofactor_34304 : moments 1048575 3163 34304=(103518420, 1856021289610, 1946177362702587790, 44624801988540309009565) := by
  calc
    _ = moments 1048575 3163 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [cofactor_33792,block_cofactor_33792]; rfl
private theorem block_cofactor_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (34304+d))=(1619712, 55976436992, 58695489857716736, 2028523888119706345728) := by decide +kernel
private theorem cofactor_34816 : moments 1048575 3163 34816=(105138132, 1911997726602, 2004872852560304526, 46653325876660015355293) := by
  calc
    _ = moments 1048575 3163 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [cofactor_34304,block_cofactor_34304]; rfl
private theorem block_cofactor_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (34816+d))=(1619712, 56805729536, 59565065287041536, 2089073293665141448960) := by decide +kernel
private theorem cofactor_35328 : moments 1048575 3163 35328=(106757844, 1968803456138, 2064437917847346062, 48742399170325156804253) := by
  calc
    _ = moments 1048575 3163 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [cofactor_34816,block_cofactor_34816]; rfl
private theorem block_cofactor_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (35328+d))=(1619712, 57635022080, 60434640716366336, 2150513144450205147392) := by decide +kernel
private theorem cofactor_35840 : moments 1048575 3163 35840=(108377556, 2026438478218, 2124872558563712398, 50892912314775361951645) := by
  calc
    _ = moments 1048575 3163 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [cofactor_35328,block_cofactor_35328]; rfl
private theorem block_cofactor_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (35840+d))=(1619712, 58464314624, 61304216145691136, 2212843440474897441024) := by decide +kernel
private theorem cofactor_36352 : moments 1048575 3163 36352=(109997268, 2084902792842, 2186176774709403534, 53105755755250259392669) := by
  calc
    _ = moments 1048575 3163 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [cofactor_35840,block_cofactor_35840]; rfl
private theorem block_cofactor_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (36352+d))=(1619712, 59293607168, 62173791575015936, 2276064181739218329856) := by decide +kernel
private theorem cofactor_36864 : moments 1048575 3163 36864=(111616980, 2144196400010, 2248350566284419470, 55381819936989477722525) := by
  calc
    _ = moments 1048575 3163 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [cofactor_36352,block_cofactor_36352]; rfl
private theorem block_cofactor_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (36864+d))=(1619712, 60122899712, 63043367004340736, 2340175368243167813888) := by decide +kernel
private theorem cofactor_37376 : moments 1048575 3163 37376=(113236692, 2204319299722, 2311393933288760206, 57721995305232645536413) := by
  calc
    _ = moments 1048575 3163 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [cofactor_36864,block_cofactor_36864]; rfl
private theorem block_cofactor_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (37376+d))=(1619712, 60952192256, 63912942433665536, 2405176999986745893120) := by decide +kernel
private theorem cofactor_37888 : moments 1048575 3163 37888=(114856404, 2265271491978, 2375306875722425742, 60127172305219391429533) := by
  calc
    _ = moments 1048575 3163 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [cofactor_37376,block_cofactor_37376]; rfl
private theorem block_cofactor_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (37888+d))=(1619712, 61781484800, 64782517862990336, 2471069076969952567552) := by decide +kernel
private theorem cofactor_38400 : moments 1048575 3163 38400=(116476116, 2327052976778, 2440089393585416078, 62598241382189343997085) := by
  calc
    _ = moments 1048575 3163 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [cofactor_37888,block_cofactor_37888]; rfl
private theorem block_cofactor_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3163 (38400+d))=(1619712, 62610777344, 65652093292315136, 2537851599192787837184) := by decide +kernel
private theorem cofactor_38912 : moments 1048575 3163 38912=(118095828, 2389663754122, 2505741486877731214, 65136092981382131834269) := by
  calc
    _ = moments 1048575 3163 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3163 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [cofactor_38400,block_cofactor_38400]; rfl
private theorem block_cofactor_38912 : (∑ d∈Finset.range 368, momentsAt 1048575 3163 (38912+d))=(1164168, 45513730136, 47724557736515504, 1865829226861163711736) := by decide +kernel
theorem cofactor_moments : moments 1048575 3163 39280=(119259996, 2435177484258, 2553466044614246718, 67001922208243295546005) := by
  calc
    _ = moments 1048575 3163 38912 + ∑ d∈Finset.range 368, momentsAt 1048575 3163 (38912+d) := madd _ _ 38912 368
    _ = _ := by rw [cofactor_38912,block_cofactor_38912]; rfl
end ProximityPrize.SubmissionBinaryLower.B6412JointH16Moments
