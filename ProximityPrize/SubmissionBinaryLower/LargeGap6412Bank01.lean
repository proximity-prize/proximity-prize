import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
def gapPlan25 : Plan := ⟨5396343,5397323,20972,2019,830,553,6046195360,11574021⟩
theorem gapPlan25_q1 : Ticket gapPlan25 1 1086003915738552609 ⟨1215870653447808,1312572397734,437524132578,0⟩ ⟨1217249493820572,0,0,0⟩ := by decide +kernel
theorem gapPlan25_q2 : Ticket gapPlan25 2 2172007831477105218 ⟨2431741201824120,2625144687216,875048229072,0⟩ ⟨2434498882641816,0,0,0⟩ := by decide +kernel
theorem gapPlan25_deg : gapPlan25.degree ≤ 13374 := by decide +kernel
def gapPlan25high : Plan := ⟨5396343,5397323,21272,1205,478,322,3607711541,8833494⟩
theorem gapPlan25high_q1 : Ticket gapPlan25high 1 487699640224452194 ⟨324724686414336,361278802836,120426267612,0⟩ ⟨324999515020896,84631938516,28210646172,0⟩ := by decide +kernel
theorem gapPlan25high_q2 : Ticket gapPlan25high 2 975399280448904388 ⟨649449336062688,722557566126,240852522042,0⟩ ⟨649998993275808,169263837486,56421279162,0⟩ := by decide +kernel
def gapPlan25_wit1 : B6407IntFarkas.CapWitness := ⟨true,99,965554996,640,1189,431622,1056707220,1592152152,0,0⟩
theorem gapPlan25_allow1 : Binary6407NativeCaps.allowance (gapPlan25.m-gapPlan25.tilt) gapPlan25.degree (gapPlan25.weight+gapPlan25.s*(gapPlan25.upper-1048574)) (gapPlan25.s*(gapPlan25high.gap-1)) 1 (gapPlan25.price 1) 12290359775547806 gapPlan25_wit1=true := by decide +kernel
def gapPlan25_wit2 : B6407IntFarkas.CapWitness := ⟨true,99,965554996,640,1189,431622,1056707220,3184304304,0,0⟩
theorem gapPlan25_allow2 : Binary6407NativeCaps.allowance (gapPlan25.m-gapPlan25.tilt) gapPlan25.degree (gapPlan25.weight+gapPlan25.s*(gapPlan25.upper-1048574)) (gapPlan25.s*(gapPlan25high.gap-1)) 2 (gapPlan25.price 2) 24580719551095612 gapPlan25_wit2=true := by decide +kernel
def gapPlan26 : Plan := ⟨5397324,5398196,20972,2122,874,582,6354227839,12353076⟩
theorem gapPlan26_q1 : Ticket gapPlan26 1 1219104886985965825 ⟨1434874237491048,1511692710390,503897570130,0⟩ ⟨1436489175336228,0,0,0⟩ := by decide +kernel
theorem gapPlan26_q2 : Ticket gapPlan26 2 2438209773971931650 ⟨2869748358805320,3023385304032,1007795101344,0⟩ ⟨2872978234573512,0,0,0⟩ := by decide +kernel
theorem gapPlan26_deg : gapPlan26.degree ≤ 13374 := by decide +kernel
def gapPlan26high : Plan := ⟨5397324,5398196,21272,1266,497,336,3789780839,8412022⟩
theorem gapPlan26high_q1 : Ticket gapPlan26high 1 486199563406426099 ⟨339607420445484,354162207294,118054069098,0⟩ ⟨339923464587564,38799844974,12933281658,0⟩ := by decide +kernel
theorem gapPlan26high_q2 : Ticket gapPlan26high 2 972399126812852198 ⟨679214800512804,708324374106,236108124702,0⟩ ⟨679846888796964,77599649466,25866549822,0⟩ := by decide +kernel
def gapPlan26_wit1 : B6407IntFarkas.CapWitness := ⟨true,105,1015572071,640,1126,431685,1111114619,1502030332,0,0⟩
theorem gapPlan26_allow1 : Binary6407NativeCaps.allowance (gapPlan26.m-gapPlan26.tilt) gapPlan26.degree (gapPlan26.weight+gapPlan26.s*(gapPlan26.upper-1048574)) (gapPlan26.s*(gapPlan26high.gap-1)) 1 (gapPlan26.price 1) 13790436593573901 gapPlan26_wit1=true := by decide +kernel
def gapPlan26_wit2 : B6407IntFarkas.CapWitness := ⟨true,105,1015572071,640,1126,431685,1111114619,3004060664,0,0⟩
theorem gapPlan26_allow2 : Binary6407NativeCaps.allowance (gapPlan26.m-gapPlan26.tilt) gapPlan26.degree (gapPlan26.weight+gapPlan26.s*(gapPlan26.upper-1048574)) (gapPlan26.s*(gapPlan26high.gap-1)) 2 (gapPlan26.price 2) 27580873187147802 gapPlan26_wit2=true := by decide +kernel
def gapPlan27 : Plan := ⟨5398197,5398981,20972,2033,836,557,6087216186,12665124⟩
theorem gapPlan27_q1 : Ticket gapPlan27 1 1196500443707149492 ⟨1349227820240916,1378413396054,459471132018,0⟩ ⟨1350610883708880,0,0,0⟩ := by decide +kernel
theorem gapPlan27_q2 : Ticket gapPlan27 2 2393000887414298984 ⟨2698455533932404,2756826688086,918942229362,0⟩ ⟨2701221660937680,0,0,0⟩ := by decide +kernel
theorem gapPlan27_deg : gapPlan27.degree ≤ 13374 := by decide +kernel
def gapPlan27high : Plan := ⟨5398197,5398981,21272,1051,431,287,3146884972,9979978⟩
theorem gapPlan27high_q1 : Ticket gapPlan27high 1 486452111373734844 ⟨283674654730644,375727887162,125242629054,0⟩ ⟨283861960203444,181859039802,60619679934,0⟩ := by decide +kernel
theorem gapPlan27high_q2 : Ticket gapPlan27high 2 972904222747469688 ⟨567349281033684,751455737514,250485245838,0⟩ ⟨567723891979284,363718042794,121239347598,0⟩ := by decide +kernel
def gapPlan27_wit1 : B6407IntFarkas.CapWitness := ⟨true,100,972396954,640,1178,431633,1064121419,1576388270,0,0⟩
theorem gapPlan27_allow1 : Binary6407NativeCaps.allowance (gapPlan27.m-gapPlan27.tilt) gapPlan27.degree (gapPlan27.weight+gapPlan27.s*(gapPlan27.upper-1048574)) (gapPlan27.s*(gapPlan27high.gap-1)) 1 (gapPlan27.price 1) 13537888626265156 gapPlan27_wit1=true := by decide +kernel
def gapPlan27_wit2 : B6407IntFarkas.CapWitness := ⟨true,100,972396954,640,1178,431633,1064121419,3152776540,0,0⟩
theorem gapPlan27_allow2 : Binary6407NativeCaps.allowance (gapPlan27.m-gapPlan27.tilt) gapPlan27.degree (gapPlan27.weight+gapPlan27.s*(gapPlan27.upper-1048574)) (gapPlan27.s*(gapPlan27high.gap-1)) 2 (gapPlan27.price 2) 27075777252530312 gapPlan27_wit2=true := by decide +kernel
def gapPlan28 : Plan := ⟨5398982,5399686,20972,1676,684,457,5017712097,14103678⟩
theorem gapPlan28_q1 : Ticket gapPlan28 1 1094543199036335520 ⟨1017280660190772,754260214356,251420071452,0⟩ ⟨1018056228555708,0,0,0⟩ := by decide +kernel
theorem gapPlan28_q2 : Ticket gapPlan28 2 2189086398072671040 ⟨2034561248243556,1508520377628,502840125876,0⟩ ⟨2036112385007484,0,0,0⟩ := by decide +kernel
theorem gapPlan28_deg : gapPlan28.degree ≤ 13374 := by decide +kernel
def gapPlan28high : Plan := ⟨5398982,5399686,21272,1292,566,368,3869970447,7923633⟩
theorem gapPlan28high_q1 : Ticket gapPlan28high 1 487589129378808949 ⟨351818936082000,816203834550,272067944850,0⟩ ⟨352186411484400,415470720150,138490240050,0⟩ := by decide +kernel
theorem gapPlan28high_q2 : Ticket gapPlan28high 2 975178258757617898 ⟨703637827754856,1632407568264,544135856088,0⟩ ⟨704372778559656,830941339464,276980446488,0⟩ := by decide +kernel
def gapPlan28_wit1 : B6407IntFarkas.CapWitness := ⟨true,82,1598763828,320,1377,431434,876017101,1918255605,0,0⟩
theorem gapPlan28_allow1 : Binary6407NativeCaps.allowance (gapPlan28.m-gapPlan28.tilt) gapPlan28.degree (gapPlan28.weight+gapPlan28.s*(gapPlan28.upper-1048574)) (gapPlan28.s*(gapPlan28high.gap-1)) 1 (gapPlan28.price 1) 12400870621191051 gapPlan28_wit1=true := by decide +kernel
def gapPlan28_wit2 : B6407IntFarkas.CapWitness := ⟨true,82,1598763828,320,1377,431434,876017101,3836511210,0,0⟩
theorem gapPlan28_allow2 : Binary6407NativeCaps.allowance (gapPlan28.m-gapPlan28.tilt) gapPlan28.degree (gapPlan28.weight+gapPlan28.s*(gapPlan28.upper-1048574)) (gapPlan28.s*(gapPlan28high.gap-1)) 2 (gapPlan28.price 2) 24801741242382102 gapPlan28_wit2=true := by decide +kernel
def gapPlan29 : Plan := ⟨5399687,5400308,20972,1583,649,433,4739168543,15124196⟩
theorem gapPlan29_q1 : Ticket gapPlan29 1 1110361360201448435 ⟨975370378171956,625986535806,208662178602,0⟩ ⟨976035936706272,0,0,0⟩ := by decide +kernel
theorem gapPlan29_q2 : Ticket gapPlan29 2 2220722720402896870 ⟨1950740691845904,1251973032120,417324344040,0⟩ ⟨1952071808940864,0,0,0⟩ := by decide +kernel
theorem gapPlan29_deg : gapPlan29.degree ≤ 13374 := by decide +kernel
def gapPlan29high : Plan := ⟨5399687,5400308,21272,985,401,268,2948800947,10700158⟩
theorem gapPlan29high_q1 : Ticket gapPlan29high 1 487353075052895229 ⟨266175671471868,147822072408,49274024136,0⟩ ⟨266335624053036,0,0,0⟩ := by decide +kernel
theorem gapPlan29high_q2 : Ticket gapPlan29high 2 974706150105790458 ⟨532351318065408,295644131640,98548043880,0⟩ ⟨532671223236528,0,0,0⟩ := by decide +kernel
def gapPlan29_wit1 : B6407IntFarkas.CapWitness := ⟨true,78,1512675738,320,1444,431367,832719803,2015382471,0,0⟩
theorem gapPlan29_allow1 : Binary6407NativeCaps.allowance (gapPlan29.m-gapPlan29.tilt) gapPlan29.degree (gapPlan29.weight+gapPlan29.s*(gapPlan29.upper-1048574)) (gapPlan29.s*(gapPlan29high.gap-1)) 1 (gapPlan29.price 1) 12636924947104771 gapPlan29_wit1=true := by decide +kernel
def gapPlan29_wit2 : B6407IntFarkas.CapWitness := ⟨true,78,1512675738,320,1444,431367,832719803,4030764942,0,0⟩
theorem gapPlan29_allow2 : Binary6407NativeCaps.allowance (gapPlan29.m-gapPlan29.tilt) gapPlan29.degree (gapPlan29.weight+gapPlan29.s*(gapPlan29.upper-1048574)) (gapPlan29.s*(gapPlan29high.gap-1)) 2 (gapPlan29.price 2) 25273849894209542 gapPlan29_wit2=true := by decide +kernel
def gapPlan30 : Plan := ⟨5400309,5400835,20972,1453,597,398,4349829577,14822364⟩
theorem gapPlan30_q1 : Ticket gapPlan30 1 999531905728235929 ⟨806188465435164,484381909260,161460636420,0⟩ ⟨806704960177524,0,0,0⟩ := by decide +kernel
theorem gapPlan30_q2 : Ticket gapPlan30 2 1999063811456471858 ⟨1612376876474568,968763787344,322921262448,0⟩ ⟨1613409865980072,0,0,0⟩ := by decide +kernel
theorem gapPlan30_deg : gapPlan30.degree ≤ 13374 := by decide +kernel
def gapPlan30high : Plan := ⟨5400309,5400835,21722,1074,377,264,3212012543,10369914⟩
theorem gapPlan30high_q1 : Ticket gapPlan30high 1 488330797191587020 ⟨285614741754972,155682077526,51894025842,0⟩ ⟨285793011973848,0,0,0⟩ := by decide +kernel
theorem gapPlan30high_q2 : Ticket gapPlan30high 2 976661594383174040 ⟨571229455964340,311364140706,103788046902,0⟩ ⟨571585996411656,0,0,0⟩ := by decide +kernel
def gapPlan30_wit1 : B6407IntFarkas.CapWitness := ⟨true,74,1389625344,320,1519,431292,783999629,2122869536,0,0⟩
theorem gapPlan30_allow1 : Binary6407NativeCaps.allowance (gapPlan30.m-gapPlan30.tilt) gapPlan30.degree (gapPlan30.weight+gapPlan30.s*(gapPlan30.upper-1048574)) (gapPlan30.s*(gapPlan30high.gap-1)) 1 (gapPlan30.price 1) 11659202808412980 gapPlan30_wit1=true := by decide +kernel
def gapPlan30_wit2 : B6407IntFarkas.CapWitness := ⟨true,74,1389625344,320,1519,431292,783999629,4245739072,0,0⟩
theorem gapPlan30_allow2 : Binary6407NativeCaps.allowance (gapPlan30.m-gapPlan30.tilt) gapPlan30.degree (gapPlan30.weight+gapPlan30.s*(gapPlan30.upper-1048574)) (gapPlan30.s*(gapPlan30high.gap-1)) 2 (gapPlan30.price 2) 23318405616825960 gapPlan30_wit2=true := by decide +kernel
def gapPlan31 : Plan := ⟨5400836,5401309,20972,2788,1047,719,8341020340,23350942⟩
theorem gapPlan31_q1 : Ticket gapPlan31 1 2923691070346836838 ⟨4476535645149204,2956679308224,985559769408,0⟩ ⟨4479910864697748,0,0,0⟩ := by decide +kernel
theorem gapPlan31_q2 : Ticket gapPlan31 2 5847382140693673676 ⟨8953071098567328,5913358495632,1971119498544,0⟩ ⟨8959821537744960,0,0,0⟩ := by decide +kernel
theorem gapPlan31_deg : gapPlan31.degree ≤ 13374 := by decide +kernel
def gapPlan31high : Plan := ⟨5400836,5401309,21272,864,370,243,2587219892,11515524⟩
theorem gapPlan31high_q1 : Ticket gapPlan31high 1 468958344050590148 ⟨226008433991376,135390717540,45130239180,0⟩ ⟨226116147276336,19568319300,6522773100,0⟩ := by decide +kernel
theorem gapPlan31high_q2 : Ticket gapPlan31high 2 937916688101180296 ⟨452016848354736,270781423758,90260474586,0⟩ ⟨452232274924656,39136627278,13045542426,0⟩ := by decide +kernel
def gapPlan31_wit1 : B6407IntFarkas.CapWitness := ⟨true,126,1289827124,640,953,431858,1325109562,1289876327,0,0⟩
theorem gapPlan31_allow1 : Binary6407NativeCaps.allowance (gapPlan31.m-gapPlan31.tilt) gapPlan31.degree (gapPlan31.weight+gapPlan31.s*(gapPlan31.upper-1048574)) (gapPlan31.s*(gapPlan31high.gap-1)) 1 (gapPlan31.price 1) 31031655949409852 gapPlan31_wit1=true := by decide +kernel
def gapPlan31_wit2 : B6407IntFarkas.CapWitness := ⟨true,126,1289827124,640,953,431858,1325109562,2579752654,0,0⟩
theorem gapPlan31_allow2 : Binary6407NativeCaps.allowance (gapPlan31.m-gapPlan31.tilt) gapPlan31.degree (gapPlan31.weight+gapPlan31.s*(gapPlan31.upper-1048574)) (gapPlan31.s*(gapPlan31high.gap-1)) 2 (gapPlan31.price 2) 62063311898819704 gapPlan31_wit2=true := by decide +kernel
def gapPlan32 : Plan := ⟨5401310,5401734,20972,1892,752,507,5662333413,17535981⟩
theorem gapPlan32_q1 : Ticket gapPlan32 1 1520900757625562371 ⟨1591152664458048,992242782288,330747594096,0⟩ ⟨1592275179056256,0,0,0⟩ := by decide +kernel
theorem gapPlan32_q2 : Ticket gapPlan32 2 3041801515251124742 ⟨3182305238169156,1984485510648,661495170216,0⟩ ⟨3184550267401524,0,0,0⟩ := by decide +kernel
theorem gapPlan32_deg : gapPlan32.degree ≤ 13374 := by decide +kernel
def gapPlan32high : Plan := ⟨5401310,5401734,21722,984,355,246,2943096767,11087048⟩
theorem gapPlan32high_q1 : Ticket gapPlan32high 1 482754430633506304 ⟨259637366964660,432200040930,144066680310,0⟩ ⟨259775554448820,303920669970,101306889990,0⟩ := by decide +kernel
theorem gapPlan32high_q2 : Ticket gapPlan32high 2 965508861267012608 ⟨519274710509064,864400043376,288133347792,0⟩ ⟨519551085477384,607841301456,202613767152,0⟩ := by decide +kernel
def gapPlan32_wit1 : B6407IntFarkas.CapWitness := ⟨true,92,1787140506,320,1233,431578,979800943,1787174593,0,0⟩
theorem gapPlan32_allow1 : Binary6407NativeCaps.allowance (gapPlan32.m-gapPlan32.tilt) gapPlan32.degree (gapPlan32.weight+gapPlan32.s*(gapPlan32.upper-1048574)) (gapPlan32.s*(gapPlan32high.gap-1)) 1 (gapPlan32.price 1) 17235569366493696 gapPlan32_wit1=true := by decide +kernel
def gapPlan32_wit2 : B6407IntFarkas.CapWitness := ⟨true,92,1787140506,320,1233,431578,979800943,3574349186,0,0⟩
theorem gapPlan32_allow2 : Binary6407NativeCaps.allowance (gapPlan32.m-gapPlan32.tilt) gapPlan32.degree (gapPlan32.weight+gapPlan32.s*(gapPlan32.upper-1048574)) (gapPlan32.s*(gapPlan32high.gap-1)) 2 (gapPlan32.price 2) 34471138732987392 gapPlan32_wit2=true := by decide +kernel
def gapPlan33 : Plan := ⟨5401735,5402116,20972,1675,700,464,5014419931,14329253⟩
theorem gapPlan33_q1 : Ticket gapPlan33 1 1121548068401194301 ⟨1044539181385272,752111624880,250703874960,0⟩ ⟨1045349518119672,0,0,0⟩ := by decide +kernel
theorem gapPlan33_q2 : Ticket gapPlan33 2 2243096136802388602 ⟨2089078289865732,1504223199720,501407733240,0⟩ ⟨2090698963367892,0,0,0⟩ := by decide +kernel
theorem gapPlan33_deg : gapPlan33.degree ≤ 13374 := by decide +kernel
def gapPlan33high : Plan := ⟨5401735,5402116,21722,1083,380,266,3238563983,10253853⟩
theorem gapPlan33high_q1 : Ticket gapPlan33high 1 486844210303694055 ⟨287116134613080,235199165652,78399721884,0⟩ ⟨287296187215800,71761523652,23920507884,0⟩ := by decide +kernel
theorem gapPlan33high_q2 : Ticket gapPlan33high 2 973688420607388110 ⟨574232241222276,470398309056,156799436352,0⟩ ⟨574592346427716,143523025056,47841008352,0⟩ := by decide +kernel
def gapPlan33_wit1 : B6407IntFarkas.CapWitness := ⟨true,86,1612342887,320,1315,431496,914112211,1830059945,0,0⟩
theorem gapPlan33_allow1 : Binary6407NativeCaps.allowance (gapPlan33.m-gapPlan33.tilt) gapPlan33.degree (gapPlan33.weight+gapPlan33.s*(gapPlan33.upper-1048574)) (gapPlan33.s*(gapPlan33high.gap-1)) 1 (gapPlan33.price 1) 13145789696305945 gapPlan33_wit1=true := by decide +kernel
def gapPlan33_wit2 : B6407IntFarkas.CapWitness := ⟨true,86,1612342887,320,1315,431496,914112211,3660119890,0,0⟩
theorem gapPlan33_allow2 : Binary6407NativeCaps.allowance (gapPlan33.m-gapPlan33.tilt) gapPlan33.degree (gapPlan33.weight+gapPlan33.s*(gapPlan33.upper-1048574)) (gapPlan33.s*(gapPlan33high.gap-1)) 2 (gapPlan33.price 2) 26291579392611890 gapPlan33_wit2=true := by decide +kernel
def gapPlan34 : Plan := ⟨5402117,5402460,20972,2075,807,548,6208713611,19703718⟩
theorem gapPlan34_q1 : Ticket gapPlan34 1 1859189505754239379 ⟨2127831390178212,1265476648176,421825549392,0⟩ ⟨2129282737525188,0,0,0⟩ := by decide +kernel
theorem gapPlan34_q2 : Ticket gapPlan34 2 3718379011508478758 ⟨4255662672352932,2530953235134,843651078378,0⟩ ⟨4258565367087696,0,0,0⟩ := by decide +kernel
theorem gapPlan34_deg : gapPlan34.degree ≤ 13374 := by decide +kernel
def gapPlan34high : Plan := ⟨5402117,5402460,21722,1205,438,303,3604074441,8958284⟩
theorem gapPlan34high_q1 : Ticket gapPlan34high 1 479254508849594759 ⟨315746971201296,501128047926,167042682642,0⟩ ⟨316002551222256,262470160566,87490053522,0⟩ := by decide +kernel
theorem gapPlan34high_q2 : Ticket gapPlan34high 2 958509017699189518 ⟨631493907151248,1002256041060,334085347020,0⟩ ⟨632005067193168,524940266340,174980088780,0⟩ := by decide +kernel
def gapPlan34_wit1 : B6407IntFarkas.CapWitness := ⟨true,99,972213453,640,1189,431622,1049355921,1592152152,0,0⟩
theorem gapPlan34_allow1 : Binary6407NativeCaps.allowance (gapPlan34.m-gapPlan34.tilt) gapPlan34.degree (gapPlan34.weight+gapPlan34.s*(gapPlan34.upper-1048574)) (gapPlan34.s*(gapPlan34high.gap-1)) 1 (gapPlan34.price 1) 20735491150405241 gapPlan34_wit1=true := by decide +kernel
def gapPlan34_wit2 : B6407IntFarkas.CapWitness := ⟨true,99,972213453,640,1189,431622,1049355921,3184304304,0,0⟩
theorem gapPlan34_allow2 : Binary6407NativeCaps.allowance (gapPlan34.m-gapPlan34.tilt) gapPlan34.degree (gapPlan34.weight+gapPlan34.s*(gapPlan34.upper-1048574)) (gapPlan34.s*(gapPlan34high.gap-1)) 2 (gapPlan34.price 2) 41470982300810482 gapPlan34_wit2=true := by decide +kernel
def gapPlan35 : Plan := ⟨5402461,5402769,20972,2674,1130,746,8005209837,15468088⟩
theorem gapPlan35_q1 : Ticket gapPlan35 1 1942986622067593566 ⟨2889944751264360,3296212592670,1098737530890,0⟩ ⟨2893155021892980,0,0,0⟩ := by decide +kernel
theorem gapPlan35_q2 : Ticket gapPlan35 2 3885973244135187132 ⟨5779889315660904,6592424981616,2197474993872,0⟩ ⟨5786309857053960,0,0,0⟩ := by decide +kernel
theorem gapPlan35_deg : gapPlan35.degree ≤ 13374 := by decide +kernel
def gapPlan35high : Plan := ⟨5402461,5402769,21722,1227,436,304,3669273483,8831689⟩
theorem gapPlan35high_q1 : Ticket gapPlan35high 1 477346545510041920 ⟨319327003560744,334790340984,111596780328,0⟩ ⟨319591775239944,92042744184,30680914728,0⟩ := by decide +kernel
theorem gapPlan35high_q2 : Ticket gapPlan35high 2 954693091020083840 ⟨638653970959284,669580645248,223193548416,0⟩ ⟨639183514317684,184085451648,61361817216,0⟩ := by decide +kernel
def gapPlan35_wit1 : B6407IntFarkas.CapWitness := ⟨true,138,1292527207,640,878,431933,1457370079,1292576513,0,0⟩
theorem gapPlan35_allow1 : Binary6407NativeCaps.allowance (gapPlan35.m-gapPlan35.tilt) gapPlan35.degree (gapPlan35.weight+gapPlan35.s*(gapPlan35.upper-1048574)) (gapPlan35.s*(gapPlan35high.gap-1)) 1 (gapPlan35.price 1) 22643454489958080 gapPlan35_wit1=true := by decide +kernel
def gapPlan35_wit2 : B6407IntFarkas.CapWitness := ⟨true,138,1292527207,640,878,431933,1457370079,2585153026,0,0⟩
theorem gapPlan35_allow2 : Binary6407NativeCaps.allowance (gapPlan35.m-gapPlan35.tilt) gapPlan35.degree (gapPlan35.weight+gapPlan35.s*(gapPlan35.upper-1048574)) (gapPlan35.s*(gapPlan35high.gap-1)) 2 (gapPlan35.price 2) 45286908979916160 gapPlan35_wit2=true := by decide +kernel
def gapPlan36 : Plan := ⟨5402770,5403046,20972,2322,945,632,6949492439,16612067⟩
theorem gapPlan36_q1 : Ticket gapPlan36 1 1785028767334586089 ⟨2296963958769744,2079914469336,693304823112,0⟩ ⟨2298975763800144,12927562056,4309187352,0⟩ := by decide +kernel
theorem gapPlan36_q2 : Ticket gapPlan36 2 3570057534669172178 ⟨4593927779247852,4159828818846,1386609606282,0⟩ ⟨4597951389308652,25855004286,8618334762,0⟩ := by decide +kernel
theorem gapPlan36_deg : gapPlan36.degree ≤ 13374 := by decide +kernel
def gapPlan36high : Plan := ⟨5402770,5403046,21722,1284,454,317,3839515583,8491021⟩
theorem gapPlan36high_q1 : Ticket gapPlan36high 1 479587907739779770 ⟨335421407037552,376740296550,125580098850,0⟩ ⟨335723607061392,100932905430,33644301810,0⟩ := by decide +kernel
theorem gapPlan36high_q2 : Ticket gapPlan36high 2 959175815479559540 ⟨670842774565800,753480550134,251160183378,0⟩ ⟨671447174613480,201865767894,67288589298,0⟩ := by decide +kernel
def gapPlan36_wit1 : B6407IntFarkas.CapWitness := ⟨true,116,1106431181,640,1028,431783,1223670098,1360813805,0,0⟩
theorem gapPlan36_allow1 : Binary6407NativeCaps.allowance (gapPlan36.m-gapPlan36.tilt) gapPlan36.degree (gapPlan36.weight+gapPlan36.s*(gapPlan36.upper-1048574)) (gapPlan36.s*(gapPlan36high.gap-1)) 1 (gapPlan36.price 1) 20402092260220230 gapPlan36_wit1=true := by decide +kernel
def gapPlan36_wit2 : B6407IntFarkas.CapWitness := ⟨true,116,1106431181,640,1028,431783,1223670098,2721627610,0,0⟩
theorem gapPlan36_allow2 : Binary6407NativeCaps.allowance (gapPlan36.m-gapPlan36.tilt) gapPlan36.degree (gapPlan36.weight+gapPlan36.s*(gapPlan36.upper-1048574)) (gapPlan36.s*(gapPlan36high.gap-1)) 2 (gapPlan36.price 2) 40804184520440460 gapPlan36_wit2=true := by decide +kernel
def gapPlan37 : Plan := ⟨5403047,5403295,20972,2028,848,562,6070551473,15460956⟩
theorem gapPlan37_q1 : Ticket gapPlan37 1 1465961344803957352 ⟨1652695490218596,1382791947786,460930649262,0⟩ ⟨1654103746405992,0,0,0⟩ := by decide +kernel
theorem gapPlan37_q2 : Ticket gapPlan37 2 2931922689607914704 ⟨3305390873527212,2765583810162,921861270054,0⟩ ⟨3308207385958944,0,0,0⟩ := by decide +kernel
theorem gapPlan37_deg : gapPlan37.degree ≤ 13374 := by decide +kernel
def gapPlan37high : Plan := ⟨5403047,5403295,21722,1311,462,323,3920098448,8382897⟩
theorem gapPlan37high_q1 : Ticket gapPlan37high 1 482902796353798020 ⟨344686275582624,341266407930,113755469310,0⟩ ⟨345007063175904,49269015450,16423005150,0⟩ := by decide +kernel
theorem gapPlan37high_q2 : Ticket gapPlan37high 2 965805592707596040 ⟨689372510040744,682532776656,227510925552,0⟩ ⟨690014085227304,98537991696,32845997232,0⟩ := by decide +kernel
def gapPlan37_wit1 : B6407IntFarkas.CapWitness := ⟨true,104,976329114,640,1136,431675,1101145338,1516335383,0,0⟩
theorem gapPlan37_allow1 : Binary6407NativeCaps.allowance (gapPlan37.m-gapPlan37.tilt) gapPlan37.degree (gapPlan37.weight+gapPlan37.s*(gapPlan37.upper-1048574)) (gapPlan37.s*(gapPlan37high.gap-1)) 1 (gapPlan37.price 1) 17087203646201980 gapPlan37_wit1=true := by decide +kernel
def gapPlan37_wit2 : B6407IntFarkas.CapWitness := ⟨true,104,976329114,640,1136,431675,1101145338,3032670766,0,0⟩
theorem gapPlan37_allow2 : Binary6407NativeCaps.allowance (gapPlan37.m-gapPlan37.tilt) gapPlan37.degree (gapPlan37.weight+gapPlan37.s*(gapPlan37.upper-1048574)) (gapPlan37.s*(gapPlan37high.gap-1)) 2 (gapPlan37.price 2) 34174407292403960 gapPlan37_wit2=true := by decide +kernel
def gapPlan38 : Plan := ⟨5403296,5403515,20972,1904,754,509,5697204088,19446311⟩
theorem gapPlan38_q1 : Ticket gapPlan38 1 1694817654398972259 ⟨1783764381420192,1027624193982,342541397994,0⟩ ⟨1784889823141644,0,0,0⟩ := by decide +kernel
theorem gapPlan38_q2 : Ticket gapPlan38 2 3389635308797944518 ⟨3567528671103120,2055248337546,685082779182,0⟩ ⟨3569779554579636,0,0,0⟩ := by decide +kernel
theorem gapPlan38_deg : gapPlan38.degree ≤ 13374 := by decide +kernel
def gapPlan38high : Plan := ⟨5403296,5403515,21722,1095,393,273,3274521686,9936683⟩
theorem gapPlan38high_q1 : Ticket gapPlan38high 1 480832968718398613 ⟨287469509468412,378524242314,126174747438,0⟩ ⟨287659194162972,203159189754,67719729918,0⟩ := by decide +kernel
theorem gapPlan38high_q2 : Ticket gapPlan38high 2 961665937436797226 ⟨574938990003360,757048447296,252349482432,0⟩ ⟨575318359392480,406318342176,135439447392,0⟩ := by decide +kernel
def gapPlan38_wit1 : B6407IntFarkas.CapWitness := ⟨true,92,1796158260,320,1233,431578,982334097,1796192519,0,0⟩
theorem gapPlan38_allow1 : Binary6407NativeCaps.allowance (gapPlan38.m-gapPlan38.tilt) gapPlan38.degree (gapPlan38.weight+gapPlan38.s*(gapPlan38.upper-1048574)) (gapPlan38.s*(gapPlan38high.gap-1)) 1 (gapPlan38.price 1) 19157031281601387 gapPlan38_wit1=true := by decide +kernel
def gapPlan38_wit2 : B6407IntFarkas.CapWitness := ⟨true,92,1796158260,320,1233,431578,982334097,3592385038,0,0⟩
theorem gapPlan38_allow2 : Binary6407NativeCaps.allowance (gapPlan38.m-gapPlan38.tilt) gapPlan38.degree (gapPlan38.weight+gapPlan38.s*(gapPlan38.upper-1048574)) (gapPlan38.s*(gapPlan38high.gap-1)) 2 (gapPlan38.price 2) 38314062563202774 gapPlan38_wit2=true := by decide +kernel
def gapPlan39 : Plan := ⟨5403516,5403708,20972,1632,659,442,4883862135,20983602⟩
theorem gapPlan39_q1 : Ticket gapPlan39 1 1578471527931664361 ⟨1427637135026004,743045399298,247681799766,0⟩ ⟨1428330601434324,34229203218,11409734406,0⟩ := by decide +kernel
theorem gapPlan39_q2 : Ticket gapPlan39 2 3156943055863328722 ⟨2855274202010472,1486090764648,495363588216,0⟩ ⟨2856661134827112,68458372488,22819457496,0⟩ := by decide +kernel
theorem gapPlan39_deg : gapPlan39.degree ≤ 13374 := by decide +kernel
def gapPlan39high : Plan := ⟨5403516,5403708,21722,1137,403,281,3399791389,9630688⟩
theorem gapPlan39high_q1 : Ticket gapPlan39high 1 481851008088009390 ⟨298644390438612,403362910314,134454303438,0⟩ ⟨298854561508692,211169408634,70389802878,0⟩ := by decide +kernel
theorem gapPlan39high_q2 : Ticket gapPlan39high 2 963702016176018780 ⟨597288749863740,806725779606,268908593202,0⟩ ⟨597709092003900,422338776246,140779592082,0⟩ := by decide +kernel
def gapPlan39_wit1 : B6407IntFarkas.CapWitness := ⟨true,81,1550739047,320,1393,431418,862328177,1941648966,0,0⟩
theorem gapPlan39_allow1 : Binary6407NativeCaps.allowance (gapPlan39.m-gapPlan39.tilt) gapPlan39.degree (gapPlan39.weight+gapPlan39.s*(gapPlan39.upper-1048574)) (gapPlan39.s*(gapPlan39high.gap-1)) 1 (gapPlan39.price 1) 18138991911990610 gapPlan39_wit1=true := by decide +kernel
def gapPlan39_wit2 : B6407IntFarkas.CapWitness := ⟨true,81,1550739047,320,1393,431418,862328177,3883297932,0,0⟩
theorem gapPlan39_allow2 : Binary6407NativeCaps.allowance (gapPlan39.m-gapPlan39.tilt) gapPlan39.degree (gapPlan39.weight+gapPlan39.s*(gapPlan39.upper-1048574)) (gapPlan39.s*(gapPlan39high.gap-1)) 2 (gapPlan39.price 2) 36277983823981220 gapPlan39_wit2=true := by decide +kernel
def gapPlan40 : Plan := ⟨5403709,5403874,20972,2099,849,569,6281351697,17319003⟩
theorem gapPlan40_q1 : Ticket gapPlan40 1 1677902276589282145 ⟨1950873038984700,1569842174538,523280724846,0⟩ ⟨1952351316293340,58287058938,19429019646,0⟩ := by decide +kernel
theorem gapPlan40_q2 : Ticket gapPlan40 2 3355804553178564290 ⟨3901745965311216,3139684262208,1046561420736,0⟩ ⟨3904702519928496,116574031008,38858010336,0⟩ := by decide +kernel
theorem gapPlan40_deg : gapPlan40.degree ≤ 13374 := by decide +kernel
def gapPlan40high : Plan := ⟨5403709,5403874,21722,1340,474,331,4006716459,8155665⟩
theorem gapPlan40high_q1 : Ticket gapPlan40high 1 480834145618435861 ⟨350962123673664,365445729558,121815243186,0⟩ ⟨351305784551904,51667363638,17222454546,0⟩ := by decide +kernel
theorem gapPlan40high_q2 : Ticket gapPlan40high 2 961668291236871722 ⟨701924204307024,730891415970,243630471990,0⟩ ⟨702611526063504,103334684130,34444894710,0⟩ := by decide +kernel
def gapPlan40_wit1 : B6407IntFarkas.CapWitness := ⟨true,104,997877351,640,1136,431675,1102411630,1516335383,0,0⟩
theorem gapPlan40_allow1 : Binary6407NativeCaps.allowance (gapPlan40.m-gapPlan40.tilt) gapPlan40.degree (gapPlan40.weight+gapPlan40.s*(gapPlan40.upper-1048574)) (gapPlan40.s*(gapPlan40high.gap-1)) 1 (gapPlan40.price 1) 19155854381564139 gapPlan40_wit1=true := by decide +kernel
def gapPlan40_wit2 : B6407IntFarkas.CapWitness := ⟨true,104,997877351,640,1136,431675,1102411630,3032670766,0,0⟩
theorem gapPlan40_allow2 : Binary6407NativeCaps.allowance (gapPlan40.m-gapPlan40.tilt) gapPlan40.degree (gapPlan40.weight+gapPlan40.s*(gapPlan40.upper-1048574)) (gapPlan40.s*(gapPlan40high.gap-1)) 2 (gapPlan40.price 2) 38311708763128278 gapPlan40_wit2=true := by decide +kernel
def gapPlan41 : Plan := ⟨5403875,5404012,20972,2466,926,636,7375959863,25698964⟩
theorem gapPlan41_q1 : Ticket gapPlan41 1 2845191221061823613 ⟨3854179381998528,2062580568066,687526856022,0⟩ ⟨3856503444410964,0,0,0⟩ := by decide +kernel
theorem gapPlan41_q2 : Ticket gapPlan41 2 5690382442123647226 ⟨7708358614007712,4125161059524,1375053686508,0⟩ ⟨7713006738883656,0,0,0⟩ := by decide +kernel
theorem gapPlan41_deg : gapPlan41.degree ≤ 13374 := by decide +kernel
def gapPlan41high : Plan := ⟨5403875,5404012,21722,1192,426,296,3564315055,8916232⟩
theorem gapPlan41high_q1 : Ticket gapPlan41high 1 469086005267161696 ⟨305071381696896,593840820186,197946940062,0⟩ ⟨305315282342496,369530358426,123176786142,0⟩ := by decide +kernel
theorem gapPlan41high_q2 : Ticket gapPlan41high 2 938172010534323392 ⟨610142729173728,1187681574852,395893858284,0⟩ ⟨610630530464928,739060651332,246353550444,0⟩ := by decide +kernel
def gapPlan41_wit1 : B6407IntFarkas.CapWitness := ⟨true,114,1140903117,640,1044,431767,1199660933,1384480132,0,0⟩
theorem gapPlan41_allow1 : Binary6407NativeCaps.allowance (gapPlan41.m-gapPlan41.tilt) gapPlan41.degree (gapPlan41.weight+gapPlan41.s*(gapPlan41.upper-1048574)) (gapPlan41.s*(gapPlan41high.gap-1)) 1 (gapPlan41.price 1) 30903994732838304 gapPlan41_wit1=true := by decide +kernel
def gapPlan41_wit2 : B6407IntFarkas.CapWitness := ⟨true,114,1140903117,640,1044,431767,1199660933,2768960264,0,0⟩
theorem gapPlan41_allow2 : Binary6407NativeCaps.allowance (gapPlan41.m-gapPlan41.tilt) gapPlan41.degree (gapPlan41.weight+gapPlan41.s*(gapPlan41.upper-1048574)) (gapPlan41.s*(gapPlan41high.gap-1)) 2 (gapPlan41.price 2) 61807989465676608 gapPlan41_wit2=true := by decide +kernel
def gapPlan42 : Plan := ⟨5404013,5404127,20972,2390,916,625,7149510704,21845103⟩
theorem gapPlan42_q1 : Ticket gapPlan42 1 2361946526359410630 ⟨3107723722712808,1882975546692,627658515564,0⟩ ⟨3109916697090480,0,0,0⟩ := by decide +kernel
theorem gapPlan42_q2 : Ticket gapPlan42 2 4723893052718821260 ⟨6215447303147268,3765951011232,1255317003744,0⟩ ⟨6219833251957380,0,0,0⟩ := by decide +kernel
theorem gapPlan42_deg : gapPlan42.degree ≤ 13374 := by decide +kernel
def gapPlan42high : Plan := ⟨5404013,5404127,21722,981,370,252,2934281735,10746522⟩
theorem gapPlan42high_q1 : Ticket gapPlan42high 1 473986594261424069 ⟨255478534087176,931806631008,310602210336,0⟩ ⟨255620637172776,795356221968,265118740656,0⟩ := by decide +kernel
theorem gapPlan42high_q2 : Ticket gapPlan42high 2 947973188522848138 ⟨510957044398920,1863613175850,621204391950,0⟩ ⟨511241250570120,1590712357770,530237452590,0⟩ := by decide +kernel
def gapPlan42_wit1 : B6407IntFarkas.CapWitness := ⟨true,112,1113902285,640,1061,431750,1187047360,1408984206,0,0⟩
theorem gapPlan42_allow1 : Binary6407NativeCaps.allowance (gapPlan42.m-gapPlan42.tilt) gapPlan42.degree (gapPlan42.weight+gapPlan42.s*(gapPlan42.upper-1048574)) (gapPlan42.s*(gapPlan42high.gap-1)) 1 (gapPlan42.price 1) 26003405738575931 gapPlan42_wit1=true := by decide +kernel
def gapPlan42_wit2 : B6407IntFarkas.CapWitness := ⟨true,112,1113902285,640,1061,431750,1187047360,2817968412,0,0⟩
theorem gapPlan42_allow2 : Binary6407NativeCaps.allowance (gapPlan42.m-gapPlan42.tilt) gapPlan42.degree (gapPlan42.weight+gapPlan42.s*(gapPlan42.upper-1048574)) (gapPlan42.s*(gapPlan42high.gap-1)) 2 (gapPlan42.price 2) 52006811477151862 gapPlan42_wit2=true := by decide +kernel
def gapPlan43 : Plan := ⟨5404128,5404223,20972,2823,1058,727,8443498042,25351793⟩
theorem gapPlan43_q1 : Ticket gapPlan43 1 3211749752744511220 ⟨4978132536166176,3352767744726,1117589248242,0⟩ ⟨4981510806314016,114413178006,38137726002,0⟩ := by decide +kernel
theorem gapPlan43_q2 : Ticket gapPlan43 2 6423499505489022440 ⟨9956264875947072,6705535362732,2235178454244,0⟩ ⟨9963021416242752,228826229292,76275409764,0⟩ := by decide +kernel
theorem gapPlan43_deg : gapPlan43.degree ≤ 13374 := by decide +kernel
def gapPlan43high : Plan := ⟨5404128,5404223,21722,1382,488,341,4132139674,7654288⟩
theorem gapPlan43high_q1 : Ticket gapPlan43high 1 465256009091712335 ⟨350070616324332,350187427404,116729142468,0⟩ ⟨350447097242412,6957308124,2319102708,0⟩ := by decide +kernel
theorem gapPlan43high_q2 : Ticket gapPlan43high 2 930512018183424670 ⟨700141186904820,700374810996,233458270332,0⟩ ⟨700894148740980,13914572436,4638190812,0⟩ := by decide +kernel
def gapPlan43_wit1 : B6407IntFarkas.CapWitness := ⟨true,129,1305162548,640,933,431878,1366425196,1305212336,0,0⟩
theorem gapPlan43_allow1 : Binary6407NativeCaps.allowance (gapPlan43.m-gapPlan43.tilt) gapPlan43.degree (gapPlan43.weight+gapPlan43.s*(gapPlan43.upper-1048574)) (gapPlan43.s*(gapPlan43high.gap-1)) 1 (gapPlan43.price 1) 34733990908287665 gapPlan43_wit1=true := by decide +kernel
def gapPlan43_wit2 : B6407IntFarkas.CapWitness := ⟨true,129,1305162548,640,933,431878,1366425196,2610424672,0,0⟩
theorem gapPlan43_allow2 : Binary6407NativeCaps.allowance (gapPlan43.m-gapPlan43.tilt) gapPlan43.degree (gapPlan43.weight+gapPlan43.s*(gapPlan43.upper-1048574)) (gapPlan43.s*(gapPlan43high.gap-1)) 2 (gapPlan43.price 2) 69467981816575330 gapPlan43_wit2=true := by decide +kernel
def gapPlan44 : Plan := ⟨5404224,5404308,20972,2396,939,636,7168377567,18616699⟩
theorem gapPlan44_q1 : Ticket gapPlan44 1 2034987225568931257 ⟨2690640499324500,1972904814198,657634938066,0⟩ ⟨2692890444405168,0,0,0⟩ := by decide +kernel
theorem gapPlan44_q2 : Ticket gapPlan44 2 4069974451137862514 ⟨5381280854100792,3945809527380,1315269842460,0⟩ ⟨5385780744329472,0,0,0⟩ := by decide +kernel
theorem gapPlan44_deg : gapPlan44.degree ≤ 13374 := by decide +kernel
def gapPlan44high : Plan := ⟨5404224,5404308,21722,1426,521,360,4264565431,7517663⟩
theorem gapPlan44high_q1 : Ticket gapPlan44high 1 477275822867448007 ⟨371994843664464,569978862840,189992954280,0⟩ ⟨372420477971664,170911990440,56970663480,0⟩ := by decide +kernel
theorem gapPlan44high_q2 : Ticket gapPlan44high 2 954551645734896014 ⟨743989637836284,1139957652150,379985884050,0⟩ ⟨744840906450684,341823907350,113941302450,0⟩ := by decide +kernel
def gapPlan44_wit1 : B6407IntFarkas.CapWitness := ⟨true,115,1125829837,640,1036,431775,1216096735,1372544959,0,0⟩
theorem gapPlan44_allow1 : Binary6407NativeCaps.allowance (gapPlan44.m-gapPlan44.tilt) gapPlan44.degree (gapPlan44.weight+gapPlan44.s*(gapPlan44.upper-1048574)) (gapPlan44.s*(gapPlan44high.gap-1)) 1 (gapPlan44.price 1) 22714177132551993 gapPlan44_wit1=true := by decide +kernel
def gapPlan44_wit2 : B6407IntFarkas.CapWitness := ⟨true,115,1125829837,640,1036,431775,1216096735,2745089918,0,0⟩
theorem gapPlan44_allow2 : Binary6407NativeCaps.allowance (gapPlan44.m-gapPlan44.tilt) gapPlan44.degree (gapPlan44.weight+gapPlan44.s*(gapPlan44.upper-1048574)) (gapPlan44.s*(gapPlan44high.gap-1)) 2 (gapPlan44.price 2) 45428354265103986 gapPlan44_wit2=true := by decide +kernel
def gapPlan45 : Plan := ⟨5404309,5404384,20972,1813,762,504,5426602915,15808469⟩
theorem gapPlan45_q1 : Ticket gapPlan45 1 1342232599717773083 ⟨1353961551733344,1230575013666,410191671222,0⟩ ⟨1354944234223104,193031142066,64343714022,0⟩ := by decide +kernel
theorem gapPlan45_q2 : Ticket gapPlan45 2 2684465199435546166 ⟨2707923017808168,2461149952326,820383317442,0⟩ ⟨2709888382787688,386062209126,128687403042,0⟩ := by decide +kernel
theorem gapPlan45_deg : gapPlan45.degree ≤ 13374 := by decide +kernel
def gapPlan45high : Plan := ⟨5404309,5404384,21722,1271,468,322,3801125751,8539187⟩
theorem gapPlan45high_q1 : Ticket gapPlan45high 1 484247316986187777 ⟨336914558386176,821983305204,273994435068,0⟩ ⟨337217792510496,536235205284,178745068428,0⟩ := by decide +kernel
theorem gapPlan45high_q2 : Ticket gapPlan45high 2 968494633972375554 ⟨673829077311060,1643966515584,547988838528,0⟩ ⟨674435545559700,1072470315744,357490105248,0⟩ := by decide +kernel
def gapPlan45_wit1 : B6407IntFarkas.CapWitness := ⟨true,93,1749129626,320,1220,431591,992436884,1749162988,0,0⟩
theorem gapPlan45_allow1 : Binary6407NativeCaps.allowance (gapPlan45.m-gapPlan45.tilt) gapPlan45.degree (gapPlan45.weight+gapPlan45.s*(gapPlan45.upper-1048574)) (gapPlan45.s*(gapPlan45high.gap-1)) 1 (gapPlan45.price 1) 15742683013812223 gapPlan45_wit1=true := by decide +kernel
def gapPlan45_wit2 : B6407IntFarkas.CapWitness := ⟨true,93,1749129626,320,1220,431591,992436884,3498325976,0,0⟩
theorem gapPlan45_allow2 : Binary6407NativeCaps.allowance (gapPlan45.m-gapPlan45.tilt) gapPlan45.degree (gapPlan45.weight+gapPlan45.s*(gapPlan45.upper-1048574)) (gapPlan45.s*(gapPlan45high.gap-1)) 2 (gapPlan45.price 2) 31485366027624446 gapPlan45_wit2=true := by decide +kernel
def gapPlan46 : Plan := ⟨5404385,5404453,20972,2005,821,548,6000227407,15978382⟩
theorem gapPlan46_q1 : Ticket gapPlan46 1 1485689355466943982 ⟨1652212784012700,1283954928552,427984976184,0⟩ ⟨1653554558072172,0,0,0⟩ := by decide +kernel
theorem gapPlan46_q2 : Ticket gapPlan46 2 2971378710933887964 ⟨3304425464608392,2567909780388,855969926796,0⟩ ⟨3307109012778480,0,0,0⟩ := by decide +kernel
theorem gapPlan46_deg : gapPlan46.degree ≤ 13374 := by decide +kernel
def gapPlan46high : Plan := ⟨5404385,5404453,21272,1144,472,314,3423810181,9083238⟩
theorem gapPlan46high_q1 : Ticket gapPlan46high 1 483224149806338854 ⟨306833322753468,249150367710,83050122570,0⟩ ⟨307078616313288,0,0,0⟩ := by decide +kernel
theorem gapPlan46high_q2 : Ticket gapPlan46high 2 966448299612677708 ⟨613666611722172,498300709194,166100236398,0⟩ ⟨614157198859296,0,0,0⟩ := by decide +kernel
def gapPlan46_wit1 : B6407IntFarkas.CapWitness := ⟨true,98,957638247,640,1200,431611,1045571917,1608234497,0,0⟩
theorem gapPlan46_allow1 : Binary6407NativeCaps.allowance (gapPlan46.m-gapPlan46.tilt) gapPlan46.degree (gapPlan46.weight+gapPlan46.s*(gapPlan46.upper-1048574)) (gapPlan46.s*(gapPlan46high.gap-1)) 1 (gapPlan46.price 1) 16765850193661146 gapPlan46_wit1=true := by decide +kernel
def gapPlan46_wit2 : B6407IntFarkas.CapWitness := ⟨true,98,957638247,640,1200,431611,1045571917,3216468994,0,0⟩
theorem gapPlan46_allow2 : Binary6407NativeCaps.allowance (gapPlan46.m-gapPlan46.tilt) gapPlan46.degree (gapPlan46.weight+gapPlan46.s*(gapPlan46.upper-1048574)) (gapPlan46.s*(gapPlan46high.gap-1)) 2 (gapPlan46.price 2) 33531700387322292 gapPlan46_wit2=true := by decide +kernel
def gapPlan47 : Plan := ⟨5404454,5404515,20972,2328,937,629,6966013096,17037693⟩
theorem gapPlan47_q1 : Ticket gapPlan47 1 1827849561719153856 ⟨2355123691394544,2025728581410,675242860470,0⟩ ⟨2357145811856964,0,0,0⟩ := by decide +kernel
theorem gapPlan47_q2 : Ticket gapPlan47 2 3655699123438307712 ⟨4710247244538588,4051457049114,1350485683038,0⟩ ⟨4714291485539232,0,0,0⟩ := by decide +kernel
theorem gapPlan47_deg : gapPlan47.degree ≤ 13374 := by decide +kernel
def gapPlan47high : Plan := ⟨5404454,5404515,21272,1102,479,313,3299244800,9172371⟩
theorem gapPlan47high_q1 : Ticket gapPlan47high 1 479658362440037433 ⟨295102986450228,246408990372,82136330124,0⟩ ⟨295329443120148,219965652,73321884,0⟩ := by decide +kernel
theorem gapPlan47high_q2 : Ticket gapPlan47high 2 959316724880074866 ⟨590205940723200,492817955040,164272651680,0⟩ ⟨590658854063040,439905600,146635200,0⟩ := by decide +kernel
def gapPlan47_wit1 : B6407IntFarkas.CapWitness := ⟨true,112,1104753460,640,1061,431750,1189057770,1408984206,0,0⟩
theorem gapPlan47_allow1 : Binary6407NativeCaps.allowance (gapPlan47.m-gapPlan47.tilt) gapPlan47.degree (gapPlan47.weight+gapPlan47.s*(gapPlan47.upper-1048574)) (gapPlan47.s*(gapPlan47high.gap-1)) 1 (gapPlan47.price 1) 20331637559962567 gapPlan47_wit1=true := by decide +kernel
def gapPlan47_wit2 : B6407IntFarkas.CapWitness := ⟨true,112,1104753460,640,1061,431750,1189057770,2817968412,0,0⟩
theorem gapPlan47_allow2 : Binary6407NativeCaps.allowance (gapPlan47.m-gapPlan47.tilt) gapPlan47.degree (gapPlan47.weight+gapPlan47.s*(gapPlan47.upper-1048574)) (gapPlan47.s*(gapPlan47high.gap-1)) 2 (gapPlan47.price 2) 40663275119925134 gapPlan47_wit2=true := by decide +kernel
def gapPlan48 : Plan := ⟨5404516,5404570,20972,1880,807,530,5627852379,15261040⟩
theorem gapPlan48_q1 : Ticket gapPlan48 1 1354892869041706176 ⟨1420398231679476,1204417072962,401472357654,0⟩ ⟨1421513007271476,6589014642,2196338214,0⟩ := by decide +kernel
theorem gapPlan48_q2 : Ticket gapPlan48 2 2709785738083412352 ⟨2840796370272960,2408834070396,802944690132,0⟩ ⟨2843025921456960,13177953756,4392651252,0⟩ := by decide +kernel
theorem gapPlan48_deg : gapPlan48.degree ≤ 13374 := by decide +kernel
def gapPlan48high : Plan := ⟨5404516,5404570,21722,1383,597,388,4140148667,7385270⟩
theorem gapPlan48high_q1 : Ticket gapPlan48high 1 483918165659076190 ⟨372953162870484,2071651144896,690550381632,0⟩ ⟨373398622937844,1594881603936,531627201312,0⟩ := by decide +kernel
theorem gapPlan48high_q2 : Ticket gapPlan48high 2 967836331318152380 ⟨745906275231048,4143302012016,1381100670672,0⟩ ⟨746797195365768,3189762930096,1063254310032,0⟩ := by decide +kernel
def gapPlan48_wit1 : B6407IntFarkas.CapWitness := ⟨true,99,914305844,640,1189,431622,1049355921,1592152152,0,0⟩
theorem gapPlan48_allow1 : Binary6407NativeCaps.allowance (gapPlan48.m-gapPlan48.tilt) gapPlan48.degree (gapPlan48.weight+gapPlan48.s*(gapPlan48.upper-1048574)) (gapPlan48.s*(gapPlan48high.gap-1)) 1 (gapPlan48.price 1) 16071834340923810 gapPlan48_wit1=true := by decide +kernel
def gapPlan48_wit2 : B6407IntFarkas.CapWitness := ⟨true,99,914305844,640,1189,431622,1049355921,3184304304,0,0⟩
theorem gapPlan48_allow2 : Binary6407NativeCaps.allowance (gapPlan48.m-gapPlan48.tilt) gapPlan48.degree (gapPlan48.weight+gapPlan48.s*(gapPlan48.upper-1048574)) (gapPlan48.s*(gapPlan48high.gap-1)) 2 (gapPlan48.price 2) 32143668681847620 gapPlan48_wit2=true := by decide +kernel
def gapPlan49 : Plan := ⟨5404571,5404620,20972,2152,899,596,6440899407,15735996⟩
theorem gapPlan49_q1 : Ticket gapPlan49 1 1582887443799151854 ⟨1893221944801908,1629879908526,543293302842,0⟩ ⟨1894916679612864,0,0,0⟩ := by decide +kernel
theorem gapPlan49_q2 : Ticket gapPlan49 2 3165774887598303708 ⟨3786443769274440,3259759718196,1086586572732,0⟩ ⟨3789833238962256,0,0,0⟩ := by decide +kernel
theorem gapPlan49_deg : gapPlan49.degree ≤ 13374 := by decide +kernel
def gapPlan49high : Plan := ⟨5404571,5404620,21722,1232,435,304,3683524639,8893427⟩
theorem gapPlan49high_q1 : Ticket gapPlan49high 1 481580180701183600 ⟨323220976182804,271774580742,90591526914,0⟩ ⟨323487572013204,28582513542,9527504514,0⟩ := by decide +kernel
theorem gapPlan49high_q2 : Ticket gapPlan49high 2 963160361402367200 ⟨646441916016552,543549132108,181183044036,0⟩ ⟨646975107677352,57164997708,19054999236,0⟩ := by decide +kernel
def gapPlan49_wit1 : B6407IntFarkas.CapWitness := ⟨true,110,1035678516,640,1079,431732,1165572631,1434371308,0,0⟩
theorem gapPlan49_allow1 : Binary6407NativeCaps.allowance (gapPlan49.m-gapPlan49.tilt) gapPlan49.degree (gapPlan49.weight+gapPlan49.s*(gapPlan49.upper-1048574)) (gapPlan49.s*(gapPlan49high.gap-1)) 1 (gapPlan49.price 1) 18409819298816400 gapPlan49_wit1=true := by decide +kernel
def gapPlan49_wit2 : B6407IntFarkas.CapWitness := ⟨true,110,1035678516,640,1079,431732,1165572631,2868742616,0,0⟩
theorem gapPlan49_allow2 : Binary6407NativeCaps.allowance (gapPlan49.m-gapPlan49.tilt) gapPlan49.degree (gapPlan49.weight+gapPlan49.s*(gapPlan49.upper-1048574)) (gapPlan49.s*(gapPlan49high.gap-1)) 2 (gapPlan49.price 2) 36819638597632800 gapPlan49_wit2=true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
