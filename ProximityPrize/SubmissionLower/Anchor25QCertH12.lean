import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_g10_3_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1055)) (.node (.leaf 2140) (.leaf 3255))) (.node (.node (.leaf 5421) (.leaf 7644)) (.node (.leaf 9924) (.leaf 13248)))) (.node (.node (.node (.leaf 16653) (.leaf 20139)) (.node (.leaf 24659) (.leaf 29281))) (.node (.node (.leaf 34005) (.leaf 39750)) (.node (.leaf 45615) (.leaf 51600))))) (.node (.node (.node (.node (.leaf 58590) (.leaf 65715)) (.node (.leaf 72975) (.leaf 81221))) (.node (.node (.leaf 89614) (.leaf 98154)) (.node (.leaf 107658) (.leaf 117318)))) (.node (.node (.node (.leaf 127134) (.leaf 137889)) (.node (.leaf 148806) (.leaf 159885))) (.node (.node (.leaf 171875) (.leaf 184030)) (.node (.leaf 196350) (.leaf 209550)))))) (.node (.node (.node (.node (.node (.leaf 222915) (.leaf 236446)) (.node (.leaf 250824) (.leaf 265367))) (.node (.node (.leaf 280076) (.leaf 295600)) (.node (.leaf 311288) (.leaf 327143)))) (.node (.node (.node (.leaf 343780) (.leaf 360581)) (.node (.leaf 377549) (.leaf 395267))) (.node (.node (.leaf 413148) (.leaf 431197)) (.node (.leaf 449963) (.leaf 468892))))) (.node (.node (.node (.node (.leaf 487989) (.leaf 507771)) (.node (.leaf 527715) (.leaf 547828))) (.node (.node (.leaf 568593) (.leaf 589520)) (.node (.leaf 610616) (.leaf 632332)))) (.node (.node (.node (.leaf 654209) (.leaf 676256)) (.node (.leaf 698890) (.leaf 721685))) (.node (.node (.leaf 744650) (.leaf 768170)) (.node (.leaf 791850) (.leaf 815701))))))) (.node (.node (.node (.node (.node (.node (.leaf 840074) (.leaf 864607)) (.node (.leaf 889311) (.leaf 914505))) (.node (.node (.leaf 939858) (.leaf 965383)) (.node (.leaf 991365) (.leaf 1017506)))) (.node (.node (.node (.leaf 1043819) (.leaf 1070557)) (.node (.leaf 1097453) (.leaf 1124522))) (.node (.node (.leaf 1151983) (.leaf 1179602)) (.node (.leaf 1207394) (.leaf 1235546))))) (.node (.node (.node (.node (.leaf 1263855) (.leaf 1292338)) (.node (.leaf 1321148) (.leaf 1350115))) (.node (.node (.leaf 1379256) (.leaf 1408692)) (.node (.leaf 1438284) (.leaf 1468051)))) (.node (.node (.node (.leaf 1498080) (.leaf 1528265)) (.node (.leaf 1558625) (.leaf 1589215))) (.node (.node (.leaf 1619960) (.leaf 1650881)) (.node (.leaf 1681999) (.leaf 1713272)))))) (.node (.node (.node (.node (.node (.leaf 1744721) (.leaf 1776335)) (.node (.leaf 1808104) (.leaf 1840018))) (.node (.node (.leaf 1872067) (.leaf 1904242)) (.node (.leaf 1936534) (.leaf 1968934)))) (.node (.node (.node (.leaf 2001434) (.leaf 2034026)) (.node (.leaf 2066702) (.leaf 2099455))) (.node (.node (.leaf 2132278) (.leaf 2165164)) (.node (.leaf 2198107) (.leaf 2231101))))) (.node (.node (.node (.node (.leaf 2264140) (.leaf 2297219)) (.node (.leaf 2330333) (.leaf 2363477))) (.node (.node (.leaf 2396647) (.leaf 2429839)) (.node (.leaf 2463049) (.leaf 2496274)))) (.node (.node (.node (.leaf 2529511) (.leaf 2562757)) (.node (.leaf 2596010) (.leaf 2629268))) (.node (.node (.leaf 2662529) (.leaf 2695792)) (.node (.leaf 2729056) (.leaf 2762320)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2795584) (.leaf 2828848)) (.node (.leaf 2862112) (.leaf 2895376))) (.node (.node (.leaf 2928640) (.leaf 2961904)) (.node (.leaf 2995168) (.leaf 3028432)))) (.node (.node (.node (.leaf 3061696) (.leaf 3094960)) (.node (.leaf 3128224) (.leaf 3161488))) (.node (.node (.leaf 3194752) (.leaf 3228016)) (.node (.leaf 3261280) (.leaf 3294544))))) (.node (.node (.node (.node (.leaf 3327808) (.leaf 3361072)) (.node (.leaf 3394336) (.leaf 3427600))) (.node (.node (.leaf 3460864) (.leaf 3494128)) (.node (.leaf 3527392) (.leaf 3560656)))) (.node (.node (.node (.leaf 3593920) (.leaf 3627184)) (.node (.leaf 3660448) (.leaf 3693712))) (.node (.node (.leaf 3726976) (.leaf 3760240)) (.node (.leaf 3793504) (.leaf 3826768)))))) (.node (.node (.node (.node (.node (.leaf 3860032) (.leaf 3893296)) (.node (.leaf 3926560) (.leaf 3959824))) (.node (.node (.leaf 3993088) (.leaf 4026352)) (.node (.leaf 4059616) (.leaf 4092880)))) (.node (.node (.node (.leaf 4126144) (.leaf 4159408)) (.node (.leaf 4192672) (.leaf 4225936))) (.node (.node (.leaf 4259200) (.leaf 4292464)) (.node (.leaf 4325728) (.leaf 4358992))))) (.node (.node (.node (.node (.leaf 4392256) (.leaf 4425520)) (.node (.leaf 4458784) (.leaf 4492048))) (.node (.node (.leaf 4525312) (.leaf 4558576)) (.node (.leaf 4591840) (.leaf 4625104)))) (.node (.node (.node (.leaf 4658368) (.leaf 4691632)) (.node (.leaf 4724896) (.leaf 4758160))) (.node (.node (.leaf 4791424) (.leaf 4824688)) (.node (.leaf 4857952) (.leaf 4891216))))))) (.node (.node (.node (.node (.node (.node (.leaf 4924480) (.leaf 4957744)) (.node (.leaf 4991008) (.leaf 5024272))) (.node (.node (.leaf 5057536) (.leaf 5090800)) (.node (.leaf 5124064) (.leaf 5157328)))) (.node (.node (.node (.leaf 5190592) (.leaf 5223856)) (.node (.leaf 5257120) (.leaf 5290384))) (.node (.node (.leaf 5323648) (.leaf 5356912)) (.node (.leaf 5390176) (.leaf 5423440))))) (.node (.node (.node (.node (.leaf 5456704) (.leaf 5489968)) (.node (.leaf 5523232) (.leaf 5556496))) (.node (.node (.leaf 5589760) (.leaf 5623024)) (.node (.leaf 5656288) (.leaf 5689552)))) (.node (.node (.node (.leaf 5722816) (.leaf 5756080)) (.node (.leaf 5789344) (.leaf 5822608))) (.node (.node (.leaf 5855872) (.leaf 5889136)) (.node (.leaf 5922400) (.leaf 5955664)))))) (.node (.node (.node (.node (.node (.leaf 5988928) (.leaf 6022192)) (.node (.leaf 6055456) (.leaf 6088720))) (.node (.node (.leaf 6121984) (.leaf 6155248)) (.node (.leaf 6188512) (.leaf 6221776)))) (.node (.node (.node (.leaf 6255040) (.leaf 6288304)) (.node (.leaf 6321568) (.leaf 6354832))) (.node (.node (.leaf 6388096) (.leaf 6421360)) (.node (.leaf 6454624) (.leaf 6487888))))) (.node (.node (.node (.node (.leaf 6521152) (.leaf 6554416)) (.node (.leaf 6587680) (.leaf 6620944))) (.node (.node (.leaf 6654208) (.leaf 6687472)) (.node (.leaf 6720736) (.leaf 6754000)))) (.node (.node (.node (.leaf 6787264) (.leaf 6820528)) (.node (.leaf 6853792) (.leaf 6887056))) (.node (.node (.leaf 6920320) (.leaf 6953584)) (.node (.leaf 6986848) (.leaf 7020112))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 7053376) (.leaf 7086640)) (.node (.leaf 7119904) (.leaf 7153168))) (.node (.node (.leaf 7186432) (.leaf 7219696)) (.node (.leaf 7252960) (.leaf 7286224)))) (.node (.node (.node (.leaf 7319488) (.leaf 7352752)) (.node (.leaf 7386016) (.leaf 7419280))) (.node (.node (.leaf 7452544) (.leaf 7485808)) (.node (.leaf 7519072) (.leaf 7552336))))) (.node (.node (.node (.node (.leaf 7585600) (.leaf 7618864)) (.node (.leaf 7652128) (.leaf 7685392))) (.node (.node (.leaf 7718656) (.leaf 7751920)) (.node (.leaf 7785184) (.leaf 7818448)))) (.node (.node (.node (.leaf 7851712) (.leaf 7884976)) (.node (.leaf 7918240) (.leaf 7951504))) (.node (.node (.leaf 7984768) (.leaf 8018032)) (.node (.leaf 8051296) (.leaf 8084560)))))) (.node (.node (.node (.node (.node (.leaf 8117824) (.leaf 8151088)) (.node (.leaf 8184352) (.leaf 8217616))) (.node (.node (.leaf 8250880) (.leaf 8284144)) (.node (.leaf 8317408) (.leaf 8350672)))) (.node (.node (.node (.leaf 8383936) (.leaf 8417200)) (.node (.leaf 8450464) (.leaf 8483728))) (.node (.node (.leaf 8516992) (.leaf 8550256)) (.node (.leaf 8583520) (.leaf 8616784))))) (.node (.node (.node (.node (.leaf 8650048) (.leaf 8683312)) (.node (.leaf 8716576) (.leaf 8749840))) (.node (.node (.leaf 8783104) (.leaf 8816368)) (.node (.leaf 8849632) (.leaf 8882896)))) (.node (.node (.node (.leaf 8916160) (.leaf 8949424)) (.node (.leaf 8982688) (.leaf 9015952))) (.node (.node (.leaf 9049216) (.leaf 9082480)) (.node (.leaf 9115744) (.leaf 9149008))))))) (.node (.node (.node (.node (.node (.node (.leaf 9182272) (.leaf 9215536)) (.node (.leaf 9248800) (.leaf 9282064))) (.node (.node (.leaf 9315328) (.leaf 9348592)) (.node (.leaf 9381856) (.leaf 9415120)))) (.node (.node (.node (.leaf 9448384) (.leaf 9481648)) (.node (.leaf 9514912) (.leaf 9548176))) (.node (.node (.leaf 9581440) (.leaf 9614704)) (.node (.leaf 9647968) (.leaf 9681232))))) (.node (.node (.node (.node (.leaf 9714496) (.leaf 9747760)) (.node (.leaf 9781024) (.leaf 9814288))) (.node (.node (.leaf 9847552) (.leaf 9880816)) (.node (.leaf 9914080) (.leaf 9947344)))) (.node (.node (.node (.leaf 9980608) (.leaf 10013872)) (.node (.leaf 10047136) (.leaf 10080400))) (.node (.node (.leaf 10113664) (.leaf 10146928)) (.node (.leaf 10180192) (.leaf 10213456)))))) (.node (.node (.node (.node (.node (.leaf 10246720) (.leaf 10279984)) (.node (.leaf 10313248) (.leaf 10346512))) (.node (.node (.leaf 10379776) (.leaf 10413040)) (.node (.leaf 10446304) (.leaf 10479568)))) (.node (.node (.node (.leaf 10512832) (.leaf 10546096)) (.node (.leaf 10579360) (.leaf 10612624))) (.node (.node (.leaf 10645888) (.leaf 10679152)) (.node (.leaf 10712416) (.leaf 10745680))))) (.node (.node (.node (.node (.leaf 10778944) (.leaf 10812208)) (.node (.leaf 10845472) (.leaf 10878736))) (.node (.node (.leaf 10912000) (.leaf 10945264)) (.node (.leaf 10978528) (.leaf 11011792)))) (.node (.node (.node (.leaf 11045056) (.leaf 11078320)) (.node (.leaf 11111584) (.leaf 11144848))) (.node (.node (.leaf 11178112) (.leaf 11211376)) (.node (.leaf 11244640) (.leaf 11277904)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 11311168) (.leaf 11344432)) (.node (.leaf 11377696) (.leaf 11410960))) (.node (.node (.leaf 11444224) (.leaf 11477488)) (.node (.leaf 11510752) (.leaf 11544016)))) (.node (.node (.node (.leaf 11577280) (.leaf 11610544)) (.node (.leaf 11643808) (.leaf 11677072))) (.node (.node (.leaf 11710336) (.leaf 11743600)) (.node (.leaf 11776864) (.leaf 11810128))))) (.node (.node (.node (.node (.leaf 11843392) (.leaf 11876656)) (.node (.leaf 11909920) (.leaf 11943184))) (.node (.node (.leaf 11976448) (.leaf 12009712)) (.node (.leaf 12042976) (.leaf 12076240)))) (.node (.node (.node (.leaf 12109504) (.leaf 12142768)) (.node (.leaf 12176032) (.leaf 12209296))) (.node (.node (.leaf 12242560) (.leaf 12275824)) (.node (.leaf 12309088) (.leaf 12342352)))))) (.node (.node (.node (.node (.node (.leaf 12375616) (.leaf 12408880)) (.node (.leaf 12442144) (.leaf 12475408))) (.node (.node (.leaf 12508672) (.leaf 12541936)) (.node (.leaf 12575200) (.leaf 12608464)))) (.node (.node (.node (.leaf 12641728) (.leaf 12674992)) (.node (.leaf 12708256) (.leaf 12741520))) (.node (.node (.leaf 12774784) (.leaf 12808048)) (.node (.leaf 12841312) (.leaf 12874576))))) (.node (.node (.node (.node (.leaf 12907840) (.leaf 12941104)) (.node (.leaf 12974368) (.leaf 13007632))) (.node (.node (.leaf 13040896) (.leaf 13074160)) (.node (.leaf 13107424) (.leaf 13140688)))) (.node (.node (.node (.leaf 13173952) (.leaf 13207216)) (.node (.leaf 13240480) (.leaf 13273744))) (.node (.node (.leaf 13307008) (.leaf 13340272)) (.node (.leaf 13373536) (.leaf 13406800))))))) (.node (.node (.node (.node (.node (.node (.leaf 13440064) (.leaf 13473328)) (.node (.leaf 13506592) (.leaf 13539856))) (.node (.node (.leaf 13573120) (.leaf 13606384)) (.node (.leaf 13639648) (.leaf 13672912)))) (.node (.node (.node (.leaf 13706176) (.leaf 13739440)) (.node (.leaf 13772704) (.leaf 13805968))) (.node (.node (.leaf 13839232) (.leaf 13872496)) (.node (.leaf 13905760) (.leaf 13939024))))) (.node (.node (.node (.node (.leaf 13972288) (.leaf 14005552)) (.node (.leaf 14038816) (.leaf 14072080))) (.node (.node (.leaf 14105344) (.leaf 14138608)) (.node (.leaf 14171872) (.leaf 14205136)))) (.node (.node (.node (.leaf 14238400) (.leaf 14271664)) (.node (.leaf 14304928) (.leaf 14338192))) (.node (.node (.leaf 14371456) (.leaf 14404720)) (.node (.leaf 14437984) (.leaf 14471248)))))) (.node (.node (.node (.node (.node (.leaf 14504512) (.leaf 14537776)) (.node (.leaf 14571040) (.leaf 14604304))) (.node (.node (.leaf 14637568) (.leaf 14670832)) (.node (.leaf 14704096) (.leaf 14737360)))) (.node (.node (.node (.leaf 14770624) (.leaf 14803888)) (.node (.leaf 14837152) (.leaf 14870416))) (.node (.node (.leaf 14903680) (.leaf 14936944)) (.node (.leaf 14970208) (.leaf 15003472))))) (.node (.node (.node (.node (.leaf 15036736) (.leaf 15070000)) (.node (.leaf 15103264) (.leaf 15136528))) (.node (.node (.leaf 15169792) (.leaf 15203056)) (.node (.leaf 15236320) (.leaf 15269584)))) (.node (.node (.node (.leaf 15302848) (.leaf 15336112)) (.node (.leaf 15369376) (.leaf 15402640))) (.node (.node (.leaf 15435904) (.leaf 15469168)) (.node (.leaf 15502432) (.leaf 15535696))))))))))
private def pT_g10_3_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21944)) (.node (.leaf 24528) (.leaf 27331))) (.node (.node (.leaf 30364) (.leaf 33638)) (.node (.leaf 37164) (.leaf 40952)))) (.node (.node (.node (.leaf 45014) (.leaf 49360)) (.node (.leaf 54001) (.leaf 58948))) (.node (.node (.leaf 64212) (.leaf 69803)) (.node (.leaf 75733) (.leaf 82012))))) (.node (.node (.node (.node (.leaf 88651) (.leaf 95661)) (.node (.leaf 103053) (.leaf 110837))) (.node (.node (.leaf 119025) (.leaf 127627)) (.node (.leaf 136654) (.leaf 146117)))) (.node (.node (.node (.leaf 156027) (.leaf 166394)) (.node (.leaf 177230) (.leaf 188545))) (.node (.node (.leaf 200350) (.leaf 212656)) (.node (.leaf 225474) (.leaf 238814))))))) (.node (.node (.node (.node (.node (.node (.leaf 252688) (.leaf 267106)) (.node (.leaf 282079) (.leaf 297618))) (.node (.node (.leaf 313734) (.leaf 330437)) (.node (.leaf 347739) (.leaf 365650)))) (.node (.node (.node (.leaf 384181) (.leaf 403343)) (.node (.leaf 423147) (.leaf 443603))) (.node (.node (.leaf 464723) (.leaf 486517)) (.node (.leaf 508996) (.leaf 532171))))) (.node (.node (.node (.node (.leaf 556053) (.leaf 580652)) (.node (.leaf 605980) (.leaf 632047))) (.node (.node (.leaf 658864) (.leaf 686442)) (.node (.leaf 714792) (.leaf 743924)))) (.node (.node (.node (.leaf 773850) (.leaf 804580)) (.node (.leaf 836125) (.leaf 868496))) (.node (.node (.leaf 901704) (.leaf 935759)) (.node (.leaf 970673) (.leaf 1006456)))))) (.node (.node (.node (.node (.node (.leaf 1043119) (.leaf 1080673)) (.node (.leaf 1119128) (.leaf 1158494))) (.node (.node (.leaf 1198781) (.leaf 1239998)) (.node (.leaf 1282154) (.leaf 1325258)))) (.node (.node (.node (.leaf 1369318) (.leaf 1414342)) (.node (.leaf 1460338) (.leaf 1507313))) (.node (.node (.leaf 1555274) (.leaf 1604228)) (.node (.leaf 1654181) (.leaf 1705139))))) (.node (.node (.node (.node (.leaf 1757108) (.leaf 1810093)) (.node (.leaf 1864099) (.leaf 1919131))) (.node (.node (.leaf 1975193) (.leaf 2032289)) (.node (.leaf 2090423) (.leaf 2149598)))) (.node (.node (.node (.leaf 2209817) (.leaf 2271083)) (.node (.leaf 2333398) (.leaf 2396764))) (.node (.node (.leaf 2461183) (.leaf 2526656)) (.node (.leaf 2593184) (.leaf 2660768)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2729408) (.leaf 2799104)) (.node (.leaf 2869856) (.leaf 2941664))) (.node (.node (.leaf 3014528) (.leaf 3088448)) (.node (.leaf 3163424) (.leaf 3239456)))) (.node (.node (.node (.leaf 3316544) (.leaf 3394688)) (.node (.leaf 3473888) (.leaf 3554144))) (.node (.node (.leaf 3635456) (.leaf 3717824)) (.node (.leaf 3801248) (.leaf 3885728))))) (.node (.node (.node (.node (.leaf 3971264) (.leaf 4057856)) (.node (.leaf 4145504) (.leaf 4234208))) (.node (.node (.leaf 4323968) (.leaf 4414784)) (.node (.leaf 4506656) (.leaf 4599584)))) (.node (.node (.node (.leaf 4693568) (.leaf 4788608)) (.node (.leaf 4884704) (.leaf 4981856))) (.node (.node (.leaf 5080064) (.leaf 5179328)) (.node (.leaf 5279648) (.leaf 5381024)))))) (.node (.node (.node (.node (.node (.leaf 5483456) (.leaf 5586944)) (.node (.leaf 5691488) (.leaf 5797088))) (.node (.node (.leaf 5903744) (.leaf 6011456)) (.node (.leaf 6120224) (.leaf 6230048)))) (.node (.node (.node (.leaf 6340928) (.leaf 6452864)) (.node (.leaf 6565856) (.leaf 6679904))) (.node (.node (.leaf 6795008) (.leaf 6911168)) (.node (.leaf 7028384) (.leaf 7146656))))) (.node (.node (.node (.node (.leaf 7265984) (.leaf 7386368)) (.node (.leaf 7507808) (.leaf 7630304))) (.node (.node (.leaf 7753856) (.leaf 7878464)) (.node (.leaf 8004128) (.leaf 8130848)))) (.node (.node (.node (.leaf 8258624) (.leaf 8387456)) (.node (.leaf 8517344) (.leaf 8648288))) (.node (.node (.leaf 8780288) (.leaf 8913344)) (.node (.leaf 9047456) (.leaf 9182624))))))) (.node (.node (.node (.node (.node (.node (.leaf 9318848) (.leaf 9456128)) (.node (.leaf 9594464) (.leaf 9733856))) (.node (.node (.leaf 9874304) (.leaf 10015808)) (.node (.leaf 10158368) (.leaf 10301984)))) (.node (.node (.node (.leaf 10446656) (.leaf 10592384)) (.node (.leaf 10739168) (.leaf 10887008))) (.node (.node (.leaf 11035904) (.leaf 11185856)) (.node (.leaf 11336864) (.leaf 11488928))))) (.node (.node (.node (.node (.leaf 11642048) (.leaf 11796224)) (.node (.leaf 11951456) (.leaf 12107744))) (.node (.node (.leaf 12265088) (.leaf 12423488)) (.node (.leaf 12582944) (.leaf 12743456)))) (.node (.node (.node (.leaf 12905024) (.leaf 13067648)) (.node (.leaf 13231328) (.leaf 13396064))) (.node (.node (.leaf 13561856) (.leaf 13728704)) (.node (.leaf 13896608) (.leaf 14065568)))))) (.node (.node (.node (.node (.node (.leaf 14235584) (.leaf 14406656)) (.node (.leaf 14578784) (.leaf 14751968))) (.node (.node (.leaf 14926208) (.leaf 15101504)) (.node (.leaf 15277856) (.leaf 15455264)))) (.node (.node (.node (.leaf 15633728) (.leaf 15813248)) (.node (.leaf 15993824) (.leaf 16175456))) (.node (.node (.leaf 16358144) (.leaf 16541888)) (.node (.leaf 16726688) (.leaf 16912544))))) (.node (.node (.node (.node (.leaf 17099456) (.leaf 17287424)) (.node (.leaf 17476448) (.leaf 17666528))) (.node (.node (.leaf 17857664) (.leaf 18049856)) (.node (.leaf 18243104) (.leaf 18437408)))) (.node (.node (.node (.leaf 18632768) (.leaf 18829184)) (.node (.leaf 19026656) (.leaf 19225184))) (.node (.node (.leaf 19424768) (.leaf 19625408)) (.node (.leaf 19827104) (.leaf 20029856))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20233664) (.leaf 20438528)) (.node (.leaf 20644448) (.leaf 20851424))) (.node (.node (.leaf 21059456) (.leaf 21268544)) (.node (.leaf 21478688) (.leaf 21689888)))) (.node (.node (.node (.leaf 21902144) (.leaf 22115456)) (.node (.leaf 22329824) (.leaf 22545248))) (.node (.node (.leaf 22761728) (.leaf 22979264)) (.node (.leaf 23197856) (.leaf 23417504))))) (.node (.node (.node (.node (.leaf 23638208) (.leaf 23859968)) (.node (.leaf 24082784) (.leaf 24306656))) (.node (.node (.leaf 24531584) (.leaf 24757568)) (.node (.leaf 24984608) (.leaf 25212704)))) (.node (.node (.node (.leaf 25441856) (.leaf 25672064)) (.node (.leaf 25903328) (.leaf 26135648))) (.node (.node (.leaf 26369024) (.leaf 26603456)) (.node (.leaf 26838944) (.leaf 27075488)))))) (.node (.node (.node (.node (.node (.leaf 27313088) (.leaf 27551744)) (.node (.leaf 27791456) (.leaf 28032224))) (.node (.node (.leaf 28274048) (.leaf 28516928)) (.node (.leaf 28760864) (.leaf 29005856)))) (.node (.node (.node (.leaf 29251904) (.leaf 29499008)) (.node (.leaf 29747168) (.leaf 29996384))) (.node (.node (.leaf 30246656) (.leaf 30497984)) (.node (.leaf 30750368) (.leaf 31003808))))) (.node (.node (.node (.node (.leaf 31258304) (.leaf 31513856)) (.node (.leaf 31770464) (.leaf 32028128))) (.node (.node (.leaf 32286848) (.leaf 32546624)) (.node (.leaf 32807456) (.leaf 33069344)))) (.node (.node (.node (.leaf 33332288) (.leaf 33596288)) (.node (.leaf 33861344) (.leaf 34127456))) (.node (.node (.leaf 34394624) (.leaf 34662848)) (.node (.leaf 34932128) (.leaf 35202464))))))) (.node (.node (.node (.node (.node (.node (.leaf 35473856) (.leaf 35746304)) (.node (.leaf 36019808) (.leaf 36294368))) (.node (.node (.leaf 36569984) (.leaf 36846656)) (.node (.leaf 37124384) (.leaf 37403168)))) (.node (.node (.node (.leaf 37683008) (.leaf 37963904)) (.node (.leaf 38245856) (.leaf 38528864))) (.node (.node (.leaf 38812928) (.leaf 39098048)) (.node (.leaf 39384224) (.leaf 39671456))))) (.node (.node (.node (.node (.leaf 39959744) (.leaf 40249088)) (.node (.leaf 40539488) (.leaf 40830944))) (.node (.node (.leaf 41123456) (.leaf 41417024)) (.node (.leaf 41711648) (.leaf 42007328)))) (.node (.node (.node (.leaf 42304064) (.leaf 42601856)) (.node (.leaf 42900704) (.leaf 43200608))) (.node (.node (.leaf 43501568) (.leaf 43803584)) (.node (.leaf 44106656) (.leaf 44410784)))))) (.node (.node (.node (.node (.node (.leaf 44715968) (.leaf 45022208)) (.node (.leaf 45329504) (.leaf 45637856))) (.node (.node (.leaf 45947264) (.leaf 46257728)) (.node (.leaf 46569248) (.leaf 46881824)))) (.node (.node (.node (.leaf 47195456) (.leaf 47510144)) (.node (.leaf 47825888) (.leaf 48142688))) (.node (.node (.leaf 48460544) (.leaf 48779456)) (.node (.leaf 49099424) (.leaf 49420448))))) (.node (.node (.node (.node (.leaf 49742528) (.leaf 50065664)) (.node (.leaf 50389856) (.leaf 50715104))) (.node (.node (.leaf 51041408) (.leaf 51368768)) (.node (.leaf 51697184) (.leaf 52026656)))) (.node (.node (.node (.leaf 52357184) (.leaf 52688768)) (.node (.leaf 53021408) (.leaf 53355104))) (.node (.node (.leaf 53689856) (.leaf 54025664)) (.node (.leaf 54362528) (.leaf 54700448)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 55039424) (.leaf 55379456)) (.node (.leaf 55720544) (.leaf 56062688))) (.node (.node (.leaf 56405888) (.leaf 56750144)) (.node (.leaf 57095456) (.leaf 57441824)))) (.node (.node (.node (.leaf 57789248) (.leaf 58137728)) (.node (.leaf 58487264) (.leaf 58837856))) (.node (.node (.leaf 59189504) (.leaf 59542208)) (.node (.leaf 59895968) (.leaf 60250784))))) (.node (.node (.node (.node (.leaf 60606656) (.leaf 60963584)) (.node (.leaf 61321568) (.leaf 61680608))) (.node (.node (.leaf 62040704) (.leaf 62401856)) (.node (.leaf 62764064) (.leaf 63127328)))) (.node (.node (.node (.leaf 63491648) (.leaf 63857024)) (.node (.leaf 64223456) (.leaf 64590944))) (.node (.node (.leaf 64959488) (.leaf 65329088)) (.node (.leaf 65699744) (.leaf 66071456)))))) (.node (.node (.node (.node (.node (.leaf 66444224) (.leaf 66818048)) (.node (.leaf 67192928) (.leaf 67568864))) (.node (.node (.leaf 67945856) (.leaf 68323904)) (.node (.leaf 68703008) (.leaf 69083168)))) (.node (.node (.node (.leaf 69464384) (.leaf 69846656)) (.node (.leaf 70229984) (.leaf 70614368))) (.node (.node (.leaf 70999808) (.leaf 71386304)) (.node (.leaf 71773856) (.leaf 72162464))))) (.node (.node (.node (.node (.leaf 72552128) (.leaf 72942848)) (.node (.leaf 73334624) (.leaf 73727456))) (.node (.node (.leaf 74121344) (.leaf 74516288)) (.node (.leaf 74912288) (.leaf 75309344)))) (.node (.node (.node (.leaf 75707456) (.leaf 76106624)) (.node (.leaf 76506848) (.leaf 76908128))) (.node (.node (.leaf 77310464) (.leaf 77713856)) (.node (.leaf 78118304) (.leaf 78523808))))))) (.node (.node (.node (.node (.node (.node (.leaf 78930368) (.leaf 79337984)) (.node (.leaf 79746656) (.leaf 80156384))) (.node (.node (.leaf 80567168) (.leaf 80979008)) (.node (.leaf 81391904) (.leaf 81805856)))) (.node (.node (.node (.leaf 82220864) (.leaf 82636928)) (.node (.leaf 83054048) (.leaf 83472224))) (.node (.node (.leaf 83891456) (.leaf 84311744)) (.node (.leaf 84733088) (.leaf 85155488))))) (.node (.node (.node (.node (.leaf 85578944) (.leaf 86003456)) (.node (.leaf 86429024) (.leaf 86855648))) (.node (.node (.leaf 87283328) (.leaf 87712064)) (.node (.leaf 88141856) (.leaf 88572704)))) (.node (.node (.node (.leaf 89004608) (.leaf 89437568)) (.node (.leaf 89871584) (.leaf 90306656))) (.node (.node (.leaf 90742784) (.leaf 91179968)) (.node (.leaf 91618208) (.leaf 92057504)))))) (.node (.node (.node (.node (.node (.leaf 92497856) (.leaf 92939264)) (.node (.leaf 93381728) (.leaf 93825248))) (.node (.node (.leaf 94269824) (.leaf 94715456)) (.node (.leaf 95162144) (.leaf 95609888)))) (.node (.node (.node (.leaf 96058688) (.leaf 96508544)) (.node (.leaf 96959456) (.leaf 97411424))) (.node (.node (.leaf 97864448) (.leaf 98318528)) (.node (.leaf 98773664) (.leaf 99229856))))) (.node (.node (.node (.node (.leaf 99687104) (.leaf 100145408)) (.node (.leaf 100604768) (.leaf 101065184))) (.node (.node (.leaf 101526656) (.leaf 101989184)) (.node (.leaf 102452768) (.leaf 102917408)))) (.node (.node (.node (.leaf 103383104) (.leaf 103849856)) (.node (.leaf 104317664) (.leaf 104786528))) (.node (.node (.leaf 105256448) (.leaf 105727424)) (.node (.leaf 106199456) (.leaf 106672544))))))))))
private theorem hpT_g10_3_6 : buildWUTables 63 31 = (pB_g10_3_6, pT_g10_3_6) := by decide +kernel
private def pB_g10_3_9 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1443)) (.node (.leaf 2922) (.leaf 4436))) (.node (.node (.leaf 7389) (.leaf 10411)) (.node (.leaf 13500) (.leaf 18021)))) (.node (.node (.node (.leaf 22641) (.leaf 27357)) (.node (.leaf 33495) (.leaf 39759))) (.node (.node (.leaf 46145) (.leaf 53940)) (.node (.leaf 61885) (.leaf 69975))))) (.node (.node (.node (.node (.leaf 79458) (.leaf 89112)) (.node (.leaf 98931) (.leaf 110124))) (.node (.node (.leaf 121506) (.leaf 133070)) (.node (.leaf 145986) (.leaf 159106)))) (.node (.node (.node (.leaf 172422) (.leaf 187065)) (.node (.leaf 201924) (.leaf 216990))) (.node (.node (.leaf 233355) (.leaf 249945)) (.node (.leaf 266750) (.leaf 284823)))))) (.node (.node (.node (.node (.node (.leaf 303127) (.leaf 321651)) (.node (.leaf 341409) (.leaf 361401))) (.node (.node (.leaf 381615) (.leaf 403026)) (.node (.leaf 424671) (.leaf 446538)))) (.node (.node (.node (.leaf 469564) (.leaf 492824)) (.node (.leaf 516306) (.leaf 540909))) (.node (.node (.leaf 565746) (.leaf 590805)) (.node (.leaf 616947) (.leaf 643323))))) (.node (.node (.node (.node (.leaf 669921) (.leaf 697564)) (.node (.leaf 725441) (.leaf 753540))) (.node (.node (.leaf 782646) (.leaf 811986)) (.node (.leaf 841548) (.leaf 872079)))) (.node (.node (.node (.leaf 902844) (.leaf 933831)) (.node (.leaf 965749) (.leaf 997901))) (.node (.node (.leaf 1030275) (.leaf 1063542)) (.node (.leaf 1097043) (.leaf 1130766))))))) (.node (.node (.node (.node (.node (.node (.leaf 1165344) (.leaf 1200156)) (.node (.leaf 1235190) (.leaf 1271041))) (.node (.node (.leaf 1307126) (.leaf 1343433)) (.node (.leaf 1380519) (.leaf 1417839)))) (.node (.node (.node (.leaf 1455381) (.leaf 1493664)) (.node (.leaf 1532181) (.leaf 1570920))) (.node (.node (.leaf 1610362) (.leaf 1650038)) (.node (.leaf 1689936) (.leaf 1730499))))) (.node (.node (.node (.node (.leaf 1771296) (.leaf 1812315)) (.node (.leaf 1853961) (.leaf 1895841))) (.node (.node (.leaf 1937943) (.leaf 1980634)) (.node (.leaf 2023559) (.leaf 2066706)))) (.node (.node (.node (.leaf 2110404) (.leaf 2154336)) (.node (.leaf 2198490) (.leaf 2243157))) (.node (.node (.leaf 2288058) (.leaf 2333181)) (.node (.leaf 2378779) (.leaf 2424611)))))) (.node (.node (.node (.node (.node (.leaf 2470665) (.leaf 2517156)) (.node (.leaf 2563881) (.leaf 2610828))) (.node (.node (.leaf 2658174) (.leaf 2705754)) (.node (.leaf 2753556) (.leaf 2801719)))) (.node (.node (.node (.leaf 2850116) (.leaf 2898735)) (.node (.leaf 2947677) (.leaf 2996853))) (.node (.node (.leaf 3046251) (.leaf 3095934)) (.node (.leaf 3145851) (.leaf 3195990))))) (.node (.node (.node (.node (.leaf 3246376) (.leaf 3296996)) (.node (.leaf 3347838) (.leaf 3398890))) (.node (.node (.leaf 3450140) (.leaf 3501577)) (.node (.leaf 3553190) (.leaf 3604968)))) (.node (.node (.node (.leaf 3656901) (.leaf 3708979)) (.node (.leaf 3761192) (.leaf 3813531))) (.node (.node (.leaf 3865987) (.leaf 3918551)) (.node (.leaf 3971215) (.leaf 4023971)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4076811) (.leaf 4129728)) (.node (.leaf 4182715) (.leaf 4235765))) (.node (.node (.leaf 4288872) (.leaf 4342030)) (.node (.leaf 4395233) (.leaf 4448476)))) (.node (.node (.node (.leaf 4501754) (.leaf 4555062)) (.node (.leaf 4608396) (.leaf 4661752))) (.node (.node (.leaf 4715126) (.leaf 4768515)) (.node (.leaf 4821916) (.leaf 4875326))))) (.node (.node (.node (.node (.leaf 4928743) (.leaf 4982165)) (.node (.leaf 5035590) (.leaf 5089017))) (.node (.node (.leaf 5142445) (.leaf 5195873)) (.node (.leaf 5249301) (.leaf 5302729)))) (.node (.node (.node (.leaf 5356157) (.leaf 5409585)) (.node (.leaf 5463013) (.leaf 5516441))) (.node (.node (.leaf 5569869) (.leaf 5623297)) (.node (.leaf 5676725) (.leaf 5730153)))))) (.node (.node (.node (.node (.node (.leaf 5783581) (.leaf 5837009)) (.node (.leaf 5890437) (.leaf 5943865))) (.node (.node (.leaf 5997293) (.leaf 6050721)) (.node (.leaf 6104149) (.leaf 6157577)))) (.node (.node (.node (.leaf 6211005) (.leaf 6264433)) (.node (.leaf 6317861) (.leaf 6371289))) (.node (.node (.leaf 6424717) (.leaf 6478145)) (.node (.leaf 6531573) (.leaf 6585001))))) (.node (.node (.node (.node (.leaf 6638429) (.leaf 6691857)) (.node (.leaf 6745285) (.leaf 6798713))) (.node (.node (.leaf 6852141) (.leaf 6905569)) (.node (.leaf 6958997) (.leaf 7012425)))) (.node (.node (.node (.leaf 7065853) (.leaf 7119281)) (.node (.leaf 7172709) (.leaf 7226137))) (.node (.node (.leaf 7279565) (.leaf 7332993)) (.node (.leaf 7386421) (.leaf 7439849))))))) (.node (.node (.node (.node (.node (.node (.leaf 7493277) (.leaf 7546705)) (.node (.leaf 7600133) (.leaf 7653561))) (.node (.node (.leaf 7706989) (.leaf 7760417)) (.node (.leaf 7813845) (.leaf 7867273)))) (.node (.node (.node (.leaf 7920701) (.leaf 7974129)) (.node (.leaf 8027557) (.leaf 8080985))) (.node (.node (.leaf 8134413) (.leaf 8187841)) (.node (.leaf 8241269) (.leaf 8294697))))) (.node (.node (.node (.node (.leaf 8348125) (.leaf 8401553)) (.node (.leaf 8454981) (.leaf 8508409))) (.node (.node (.leaf 8561837) (.leaf 8615265)) (.node (.leaf 8668693) (.leaf 8722121)))) (.node (.node (.node (.leaf 8775549) (.leaf 8828977)) (.node (.leaf 8882405) (.leaf 8935833))) (.node (.node (.leaf 8989261) (.leaf 9042689)) (.node (.leaf 9096117) (.leaf 9149545)))))) (.node (.node (.node (.node (.node (.leaf 9202973) (.leaf 9256401)) (.node (.leaf 9309829) (.leaf 9363257))) (.node (.node (.leaf 9416685) (.leaf 9470113)) (.node (.leaf 9523541) (.leaf 9576969)))) (.node (.node (.node (.leaf 9630397) (.leaf 9683825)) (.node (.leaf 9737253) (.leaf 9790681))) (.node (.node (.leaf 9844109) (.leaf 9897537)) (.node (.leaf 9950965) (.leaf 10004393))))) (.node (.node (.node (.node (.leaf 10057821) (.leaf 10111249)) (.node (.leaf 10164677) (.leaf 10218105))) (.node (.node (.leaf 10271533) (.leaf 10324961)) (.node (.leaf 10378389) (.leaf 10431817)))) (.node (.node (.node (.leaf 10485245) (.leaf 10538673)) (.node (.leaf 10592101) (.leaf 10645529))) (.node (.node (.leaf 10698957) (.leaf 10752385)) (.node (.leaf 10805813) (.leaf 10859241))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10912669) (.leaf 10966097)) (.node (.leaf 11019525) (.leaf 11072953))) (.node (.node (.leaf 11126381) (.leaf 11179809)) (.node (.leaf 11233237) (.leaf 11286665)))) (.node (.node (.node (.leaf 11340093) (.leaf 11393521)) (.node (.leaf 11446949) (.leaf 11500377))) (.node (.node (.leaf 11553805) (.leaf 11607233)) (.node (.leaf 11660661) (.leaf 11714089))))) (.node (.node (.node (.node (.leaf 11767517) (.leaf 11820945)) (.node (.leaf 11874373) (.leaf 11927801))) (.node (.node (.leaf 11981229) (.leaf 12034657)) (.node (.leaf 12088085) (.leaf 12141513)))) (.node (.node (.node (.leaf 12194941) (.leaf 12248369)) (.node (.leaf 12301797) (.leaf 12355225))) (.node (.node (.leaf 12408653) (.leaf 12462081)) (.node (.leaf 12515509) (.leaf 12568937)))))) (.node (.node (.node (.node (.node (.leaf 12622365) (.leaf 12675793)) (.node (.leaf 12729221) (.leaf 12782649))) (.node (.node (.leaf 12836077) (.leaf 12889505)) (.node (.leaf 12942933) (.leaf 12996361)))) (.node (.node (.node (.leaf 13049789) (.leaf 13103217)) (.node (.leaf 13156645) (.leaf 13210073))) (.node (.node (.leaf 13263501) (.leaf 13316929)) (.node (.leaf 13370357) (.leaf 13423785))))) (.node (.node (.node (.node (.leaf 13477213) (.leaf 13530641)) (.node (.leaf 13584069) (.leaf 13637497))) (.node (.node (.leaf 13690925) (.leaf 13744353)) (.node (.leaf 13797781) (.leaf 13851209)))) (.node (.node (.node (.leaf 13904637) (.leaf 13958065)) (.node (.leaf 14011493) (.leaf 14064921))) (.node (.node (.leaf 14118349) (.leaf 14171777)) (.node (.leaf 14225205) (.leaf 14278633))))))) (.node (.node (.node (.node (.node (.node (.leaf 14332061) (.leaf 14385489)) (.node (.leaf 14438917) (.leaf 14492345))) (.node (.node (.leaf 14545773) (.leaf 14599201)) (.node (.leaf 14652629) (.leaf 14706057)))) (.node (.node (.node (.leaf 14759485) (.leaf 14812913)) (.node (.leaf 14866341) (.leaf 14919769))) (.node (.node (.leaf 14973197) (.leaf 15026625)) (.node (.leaf 15080053) (.leaf 15133481))))) (.node (.node (.node (.node (.leaf 15186909) (.leaf 15240337)) (.node (.leaf 15293765) (.leaf 15347193))) (.node (.node (.leaf 15400621) (.leaf 15454049)) (.node (.leaf 15507477) (.leaf 15560905)))) (.node (.node (.node (.leaf 15614333) (.leaf 15667761)) (.node (.leaf 15721189) (.leaf 15774617))) (.node (.node (.leaf 15828045) (.leaf 15881473)) (.node (.leaf 15934901) (.leaf 15988329)))))) (.node (.node (.node (.node (.node (.leaf 16041757) (.leaf 16095185)) (.node (.leaf 16148613) (.leaf 16202041))) (.node (.node (.leaf 16255469) (.leaf 16308897)) (.node (.leaf 16362325) (.leaf 16415753)))) (.node (.node (.node (.leaf 16469181) (.leaf 16522609)) (.node (.leaf 16576037) (.leaf 16629465))) (.node (.node (.leaf 16682893) (.leaf 16736321)) (.node (.leaf 16789749) (.leaf 16843177))))) (.node (.node (.node (.node (.leaf 16896605) (.leaf 16950033)) (.node (.leaf 17003461) (.leaf 17056889))) (.node (.node (.leaf 17110317) (.leaf 17163745)) (.node (.leaf 17217173) (.leaf 17270601)))) (.node (.node (.node (.leaf 17324029) (.leaf 17377457)) (.node (.leaf 17430885) (.leaf 17484313))) (.node (.node (.leaf 17537741) (.leaf 17591169)) (.node (.leaf 17644597) (.leaf 17698025)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17751453) (.leaf 17804881)) (.node (.leaf 17858309) (.leaf 17911737))) (.node (.node (.leaf 17965165) (.leaf 18018593)) (.node (.leaf 18072021) (.leaf 18125449)))) (.node (.node (.node (.leaf 18178877) (.leaf 18232305)) (.node (.leaf 18285733) (.leaf 18339161))) (.node (.node (.leaf 18392589) (.leaf 18446017)) (.node (.leaf 18499445) (.leaf 18552873))))) (.node (.node (.node (.node (.leaf 18606301) (.leaf 18659729)) (.node (.leaf 18713157) (.leaf 18766585))) (.node (.node (.leaf 18820013) (.leaf 18873441)) (.node (.leaf 18926869) (.leaf 18980297)))) (.node (.node (.node (.leaf 19033725) (.leaf 19087153)) (.node (.leaf 19140581) (.leaf 19194009))) (.node (.node (.leaf 19247437) (.leaf 19300865)) (.node (.leaf 19354293) (.leaf 19407721)))))) (.node (.node (.node (.node (.node (.leaf 19461149) (.leaf 19514577)) (.node (.leaf 19568005) (.leaf 19621433))) (.node (.node (.leaf 19674861) (.leaf 19728289)) (.node (.leaf 19781717) (.leaf 19835145)))) (.node (.node (.node (.leaf 19888573) (.leaf 19942001)) (.node (.leaf 19995429) (.leaf 20048857))) (.node (.node (.leaf 20102285) (.leaf 20155713)) (.node (.leaf 20209141) (.leaf 20262569))))) (.node (.node (.node (.node (.leaf 20315997) (.leaf 20369425)) (.node (.leaf 20422853) (.leaf 20476281))) (.node (.node (.leaf 20529709) (.leaf 20583137)) (.node (.leaf 20636565) (.leaf 20689993)))) (.node (.node (.node (.leaf 20743421) (.leaf 20796849)) (.node (.leaf 20850277) (.leaf 20903705))) (.node (.node (.leaf 20957133) (.leaf 21010561)) (.node (.leaf 21063989) (.leaf 21117417))))))) (.node (.node (.node (.node (.node (.node (.leaf 21170845) (.leaf 21224273)) (.node (.leaf 21277701) (.leaf 21331129))) (.node (.node (.leaf 21384557) (.leaf 21437985)) (.node (.leaf 21491413) (.leaf 21544841)))) (.node (.node (.node (.leaf 21598269) (.leaf 21651697)) (.node (.leaf 21705125) (.leaf 21758553))) (.node (.node (.leaf 21811981) (.leaf 21865409)) (.node (.leaf 21918837) (.leaf 21972265))))) (.node (.node (.node (.node (.leaf 22025693) (.leaf 22079121)) (.node (.leaf 22132549) (.leaf 22185977))) (.node (.node (.leaf 22239405) (.leaf 22292833)) (.node (.leaf 22346261) (.leaf 22399689)))) (.node (.node (.node (.leaf 22453117) (.leaf 22506545)) (.node (.leaf 22559973) (.leaf 22613401))) (.node (.node (.leaf 22666829) (.leaf 22720257)) (.node (.leaf 22773685) (.leaf 22827113)))))) (.node (.node (.node (.node (.node (.leaf 22880541) (.leaf 22933969)) (.node (.leaf 22987397) (.leaf 23040825))) (.node (.node (.leaf 23094253) (.leaf 23147681)) (.node (.leaf 23201109) (.leaf 23254537)))) (.node (.node (.node (.leaf 23307965) (.leaf 23361393)) (.node (.leaf 23414821) (.leaf 23468249))) (.node (.node (.leaf 23521677) (.leaf 23575105)) (.node (.leaf 23628533) (.leaf 23681961))))) (.node (.node (.node (.node (.leaf 23735389) (.leaf 23788817)) (.node (.leaf 23842245) (.leaf 23895673))) (.node (.node (.leaf 23949101) (.leaf 24002529)) (.node (.leaf 24055957) (.leaf 24109385)))) (.node (.node (.node (.leaf 24162813) (.leaf 24216241)) (.node (.leaf 24269669) (.leaf 24323097))) (.node (.node (.leaf 24376525) (.leaf 24429953)) (.node (.leaf 24483381) (.leaf 24536809))))))))))
private def pT_g10_3_9 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41040)))) (.node (.node (.node (.leaf 45146) (.leaf 49550)) (.node (.leaf 54264) (.leaf 59301))) (.node (.node (.leaf 64674) (.leaf 70395)) (.node (.leaf 76477) (.leaf 82933))))) (.node (.node (.node (.node (.leaf 89775) (.leaf 97016)) (.node (.leaf 104669) (.leaf 112746))) (.node (.node (.leaf 121260) (.leaf 130224)) (.node (.leaf 139650) (.leaf 149551)))) (.node (.node (.node (.leaf 159940) (.leaf 170829)) (.node (.leaf 182231) (.leaf 194159))) (.node (.node (.leaf 206625) (.leaf 219642)) (.node (.leaf 233223) (.leaf 247380))))))) (.node (.node (.node (.node (.node (.node (.leaf 262126) (.leaf 277474)) (.node (.leaf 293436) (.leaf 310025))) (.node (.node (.leaf 327254) (.leaf 345135)) (.node (.leaf 363681) (.leaf 382905)))) (.node (.node (.node (.leaf 402819) (.leaf 423436)) (.node (.leaf 444769) (.leaf 466830))) (.node (.node (.leaf 489632) (.leaf 513188)) (.node (.leaf 537510) (.leaf 562611))))) (.node (.node (.node (.node (.leaf 588504) (.leaf 615201)) (.node (.leaf 642715) (.leaf 671059))) (.node (.node (.leaf 700245) (.leaf 730286)) (.node (.leaf 761195) (.leaf 792984)))) (.node (.node (.node (.leaf 825666) (.leaf 859254)) (.node (.leaf 893760) (.leaf 929197))) (.node (.node (.leaf 965578) (.leaf 1002915)) (.node (.leaf 1041221) (.leaf 1080509)))))) (.node (.node (.node (.node (.node (.leaf 1120791) (.leaf 1162080)) (.node (.leaf 1204389) (.leaf 1247730))) (.node (.node (.leaf 1292116) (.leaf 1337560)) (.node (.leaf 1384074) (.leaf 1431671)))) (.node (.node (.node (.leaf 1480364) (.leaf 1530165)) (.node (.leaf 1581087) (.leaf 1633143))) (.node (.node (.leaf 1686345) (.leaf 1740706)) (.node (.leaf 1796239) (.leaf 1852956))))) (.node (.node (.node (.node (.leaf 1910870) (.leaf 1969994)) (.node (.leaf 2030340) (.leaf 2091920))) (.node (.node (.leaf 2154746) (.leaf 2218829)) (.node (.leaf 2284180) (.leaf 2350810)))) (.node (.node (.node (.leaf 2418729) (.leaf 2487947)) (.node (.leaf 2558474) (.leaf 2630319))) (.node (.node (.leaf 2703491) (.leaf 2777999)) (.node (.leaf 2853851) (.leaf 2931055)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3009619) (.leaf 3089550)) (.node (.leaf 3170855) (.leaf 3253541))) (.node (.node (.leaf 3337614) (.leaf 3423080)) (.node (.leaf 3509945) (.leaf 3598214)))) (.node (.node (.node (.leaf 3687892) (.leaf 3778984)) (.node (.leaf 3871494) (.leaf 3965426))) (.node (.node (.leaf 4060784) (.leaf 4157571)) (.node (.leaf 4255790) (.leaf 4355444))))) (.node (.node (.node (.node (.leaf 4456535) (.leaf 4559065)) (.node (.leaf 4663036) (.leaf 4768449))) (.node (.node (.leaf 4875305) (.leaf 4983605)) (.node (.leaf 5093349) (.leaf 5204537)))) (.node (.node (.node (.leaf 5317169) (.leaf 5431245)) (.node (.leaf 5546765) (.leaf 5663729))) (.node (.node (.leaf 5782137) (.leaf 5901989)) (.node (.leaf 6023285) (.leaf 6146025)))))) (.node (.node (.node (.node (.node (.leaf 6270209) (.leaf 6395837)) (.node (.leaf 6522909) (.leaf 6651425))) (.node (.node (.leaf 6781385) (.leaf 6912789)) (.node (.leaf 7045637) (.leaf 7179929)))) (.node (.node (.node (.leaf 7315665) (.leaf 7452845)) (.node (.leaf 7591469) (.leaf 7731537))) (.node (.node (.leaf 7873049) (.leaf 8016005)) (.node (.leaf 8160405) (.leaf 8306249))))) (.node (.node (.node (.node (.leaf 8453537) (.leaf 8602269)) (.node (.leaf 8752445) (.leaf 8904065))) (.node (.node (.leaf 9057129) (.leaf 9211637)) (.node (.leaf 9367589) (.leaf 9524985)))) (.node (.node (.node (.leaf 9683825) (.leaf 9844109)) (.node (.leaf 10005837) (.leaf 10169009))) (.node (.node (.leaf 10333625) (.leaf 10499685)) (.node (.leaf 10667189) (.leaf 10836137))))))) (.node (.node (.node (.node (.node (.node (.leaf 11006529) (.leaf 11178365)) (.node (.leaf 11351645) (.leaf 11526369))) (.node (.node (.leaf 11702537) (.leaf 11880149)) (.node (.leaf 12059205) (.leaf 12239705)))) (.node (.node (.node (.leaf 12421649) (.leaf 12605037)) (.node (.leaf 12789869) (.leaf 12976145))) (.node (.node (.leaf 13163865) (.leaf 13353029)) (.node (.leaf 13543637) (.leaf 13735689))))) (.node (.node (.node (.node (.leaf 13929185) (.leaf 14124125)) (.node (.leaf 14320509) (.leaf 14518337))) (.node (.node (.leaf 14717609) (.leaf 14918325)) (.node (.leaf 15120485) (.leaf 15324089)))) (.node (.node (.node (.leaf 15529137) (.leaf 15735629)) (.node (.leaf 15943565) (.leaf 16152945))) (.node (.node (.leaf 16363769) (.leaf 16576037)) (.node (.leaf 16789749) (.leaf 17004905)))))) (.node (.node (.node (.node (.node (.leaf 17221505) (.leaf 17439549)) (.node (.leaf 17659037) (.leaf 17879969))) (.node (.node (.leaf 18102345) (.leaf 18326165)) (.node (.leaf 18551429) (.leaf 18778137)))) (.node (.node (.node (.leaf 19006289) (.leaf 19235885)) (.node (.leaf 19466925) (.leaf 19699409))) (.node (.node (.leaf 19933337) (.leaf 20168709)) (.node (.leaf 20405525) (.leaf 20643785))))) (.node (.node (.node (.node (.leaf 20883489) (.leaf 21124637)) (.node (.leaf 21367229) (.leaf 21611265))) (.node (.node (.leaf 21856745) (.leaf 22103669)) (.node (.leaf 22352037) (.leaf 22601849)))) (.node (.node (.node (.leaf 22853105) (.leaf 23105805)) (.node (.leaf 23359949) (.leaf 23615537))) (.node (.node (.leaf 23872569) (.leaf 24131045)) (.node (.leaf 24390965) (.leaf 24652329))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24915137) (.leaf 25179389)) (.node (.leaf 25445085) (.leaf 25712225))) (.node (.node (.leaf 25980809) (.leaf 26250837)) (.node (.leaf 26522309) (.leaf 26795225)))) (.node (.node (.node (.leaf 27069585) (.leaf 27345389)) (.node (.leaf 27622637) (.leaf 27901329))) (.node (.node (.leaf 28181465) (.leaf 28463045)) (.node (.leaf 28746069) (.leaf 29030537))))) (.node (.node (.node (.node (.leaf 29316449) (.leaf 29603805)) (.node (.leaf 29892605) (.leaf 30182849))) (.node (.node (.leaf 30474537) (.leaf 30767669)) (.node (.leaf 31062245) (.leaf 31358265)))) (.node (.node (.node (.leaf 31655729) (.leaf 31954637)) (.node (.leaf 32254989) (.leaf 32556785))) (.node (.node (.leaf 32860025) (.leaf 33164709)) (.node (.leaf 33470837) (.leaf 33778409)))))) (.node (.node (.node (.node (.node (.leaf 34087425) (.leaf 34397885)) (.node (.leaf 34709789) (.leaf 35023137))) (.node (.node (.leaf 35337929) (.leaf 35654165)) (.node (.leaf 35971845) (.leaf 36290969)))) (.node (.node (.node (.leaf 36611537) (.leaf 36933549)) (.node (.leaf 37257005) (.leaf 37581905))) (.node (.node (.leaf 37908249) (.leaf 38236037)) (.node (.leaf 38565269) (.leaf 38895945))))) (.node (.node (.node (.node (.leaf 39228065) (.leaf 39561629)) (.node (.leaf 39896637) (.leaf 40233089))) (.node (.node (.leaf 40570985) (.leaf 40910325)) (.node (.leaf 41251109) (.leaf 41593337)))) (.node (.node (.node (.leaf 41937009) (.leaf 42282125)) (.node (.leaf 42628685) (.leaf 42976689))) (.node (.node (.leaf 43326137) (.leaf 43677029)) (.node (.leaf 44029365) (.leaf 44383145))))))) (.node (.node (.node (.node (.node (.node (.leaf 44738369) (.leaf 45095037)) (.node (.leaf 45453149) (.leaf 45812705))) (.node (.node (.leaf 46173705) (.leaf 46536149)) (.node (.leaf 46900037) (.leaf 47265369)))) (.node (.node (.node (.leaf 47632145) (.leaf 48000365)) (.node (.leaf 48370029) (.leaf 48741137))) (.node (.node (.leaf 49113689) (.leaf 49487685)) (.node (.leaf 49863125) (.leaf 50240009))))) (.node (.node (.node (.node (.leaf 50618337) (.leaf 50998109)) (.node (.leaf 51379325) (.leaf 51761985))) (.node (.node (.leaf 52146089) (.leaf 52531637)) (.node (.leaf 52918629) (.leaf 53307065)))) (.node (.node (.node (.leaf 53696945) (.leaf 54088269)) (.node (.leaf 54481037) (.leaf 54875249))) (.node (.node (.leaf 55270905) (.leaf 55668005)) (.node (.leaf 56066549) (.leaf 56466537)))))) (.node (.node (.node (.node (.node (.leaf 56867969) (.leaf 57270845)) (.node (.leaf 57675165) (.leaf 58080929))) (.node (.node (.leaf 58488137) (.leaf 58896789)) (.node (.leaf 59306885) (.leaf 59718425)))) (.node (.node (.node (.leaf 60131409) (.leaf 60545837)) (.node (.leaf 60961709) (.leaf 61379025))) (.node (.node (.leaf 61797785) (.leaf 62217989)) (.node (.leaf 62639637) (.leaf 63062729))))) (.node (.node (.node (.node (.leaf 63487265) (.leaf 63913245)) (.node (.leaf 64340669) (.leaf 64769537))) (.node (.node (.leaf 65199849) (.leaf 65631605)) (.node (.leaf 66064805) (.leaf 66499449)))) (.node (.node (.node (.leaf 66935537) (.leaf 67373069)) (.node (.leaf 67812045) (.leaf 68252465))) (.node (.node (.leaf 68694329) (.leaf 69137637)) (.node (.leaf 69582389) (.leaf 70028585)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 70476225) (.leaf 70925309)) (.node (.leaf 71375837) (.leaf 71827809))) (.node (.node (.leaf 72281225) (.leaf 72736085)) (.node (.leaf 73192389) (.leaf 73650137)))) (.node (.node (.node (.leaf 74109329) (.leaf 74569965)) (.node (.leaf 75032045) (.leaf 75495569))) (.node (.node (.leaf 75960537) (.leaf 76426949)) (.node (.leaf 76894805) (.leaf 77364105))))) (.node (.node (.node (.node (.leaf 77834849) (.leaf 78307037)) (.node (.leaf 78780669) (.leaf 79255745))) (.node (.node (.leaf 79732265) (.leaf 80210229)) (.node (.leaf 80689637) (.leaf 81170489)))) (.node (.node (.node (.leaf 81652785) (.leaf 82136525)) (.node (.leaf 82621709) (.leaf 83108337))) (.node (.node (.leaf 83596409) (.leaf 84085925)) (.node (.leaf 84576885) (.leaf 85069289)))))) (.node (.node (.node (.node (.node (.leaf 85563137) (.leaf 86058429)) (.node (.leaf 86555165) (.leaf 87053345))) (.node (.node (.leaf 87552969) (.leaf 88054037)) (.node (.leaf 88556549) (.leaf 89060505)))) (.node (.node (.node (.leaf 89565905) (.leaf 90072749)) (.node (.leaf 90581037) (.leaf 91090769))) (.node (.node (.leaf 91601945) (.leaf 92114565)) (.node (.leaf 92628629) (.leaf 93144137))))) (.node (.node (.node (.node (.leaf 93661089) (.leaf 94179485)) (.node (.leaf 94699325) (.leaf 95220609))) (.node (.node (.leaf 95743337) (.leaf 96267509)) (.node (.leaf 96793125) (.leaf 97320185)))) (.node (.node (.node (.leaf 97848689) (.leaf 98378637)) (.node (.leaf 98910029) (.leaf 99442865))) (.node (.node (.leaf 99977145) (.leaf 100512869)) (.node (.leaf 101050037) (.leaf 101588649))))))) (.node (.node (.node (.node (.node (.node (.leaf 102128705) (.leaf 102670205)) (.node (.leaf 103213149) (.leaf 103757537))) (.node (.node (.leaf 104303369) (.leaf 104850645)) (.node (.leaf 105399365) (.leaf 105949529)))) (.node (.node (.node (.leaf 106501137) (.leaf 107054189)) (.node (.leaf 107608685) (.leaf 108164625))) (.node (.node (.leaf 108722009) (.leaf 109280837)) (.node (.leaf 109841109) (.leaf 110402825))))) (.node (.node (.node (.node (.leaf 110965985) (.leaf 111530589)) (.node (.leaf 112096637) (.leaf 112664129))) (.node (.node (.leaf 113233065) (.leaf 113803445)) (.node (.leaf 114375269) (.leaf 114948537)))) (.node (.node (.node (.leaf 115523249) (.leaf 116099405)) (.node (.leaf 116677005) (.leaf 117256049))) (.node (.node (.leaf 117836537) (.leaf 118418469)) (.node (.leaf 119001845) (.leaf 119586665)))))) (.node (.node (.node (.node (.node (.leaf 120172929) (.leaf 120760637)) (.node (.leaf 121349789) (.leaf 121940385))) (.node (.node (.leaf 122532425) (.leaf 123125909)) (.node (.leaf 123720837) (.leaf 124317209)))) (.node (.node (.node (.leaf 124915025) (.leaf 125514285)) (.node (.leaf 126114989) (.leaf 126717137))) (.node (.node (.leaf 127320729) (.leaf 127925765)) (.node (.leaf 128532245) (.leaf 129140169))))) (.node (.node (.node (.node (.leaf 129749537) (.leaf 130360349)) (.node (.leaf 130972605) (.leaf 131586305))) (.node (.node (.leaf 132201449) (.leaf 132818037)) (.node (.leaf 133436069) (.leaf 134055545)))) (.node (.node (.node (.leaf 134676465) (.leaf 135298829)) (.node (.leaf 135922637) (.leaf 136547889))) (.node (.node (.leaf 137174585) (.leaf 137802725)) (.node (.leaf 138432309) (.leaf 139063337))))))))))
private theorem hpT_g10_3_9 : buildWUTables 74 39 = (pB_g10_3_9, pT_g10_3_9) := by decide +kernel
private def pTbl_g10_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 6 => (pB_g10_3_6, pT_g10_3_6)
  | 9 => (pB_g10_3_9, pT_g10_3_9)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_3_7_9 : statsWU 267 74 39 = (333564, 50528087, 16054411, 9177234783) := by decide +kernel
private def ivs_g10_3_7 : List AQInterval := [⟨9, 226, 3, 892238, 1961901, 86691053763, 86298189312, 0⟩, ⟨9, 241, 3, 1961902, 3212524, 16297069644, 15924483159, 0⟩, ⟨9, 173, 0, 3212525, 4410000, 0, 0, 0⟩]
private def mask_g10_3_7 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_7 : checkProfileCanon true 7 10 3 ivs_g10_3_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_7) (mask := mask_g10_3_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_7_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_8_9 : statsWU 266 74 39 = (332120, 50142539, 15983408, 9074293467) := by decide +kernel
private def ivs_g10_3_8 : List AQInterval := [⟨9, 230, 3, 1023309, 2168881, 75811048516, 75418260686, 0⟩, ⟨9, 220, 2, 2168882, 3535336, 129715432386, 129464341002, 0⟩, ⟨9, 169, 0, 3535337, 4410000, 0, 0, 0⟩]
private def mask_g10_3_8 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (332120, 50142539, 15983408, 9074293467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_8 : checkProfileCanon true 8 10 3 ivs_g10_3_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_8) (mask := mask_g10_3_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_8_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_9_9 : statsWU 265 74 39 = (330676, 49758435, 15912405, 8972121803) := by decide +kernel
private def ivs_g10_3_9 : List AQInterval := [⟨9, 233, 3, 1154380, 2359877, 64259048516, 63868553758, 0⟩, ⟨9, 224, 2, 2359878, 3882354, 123661425027, 123408613839, 0⟩, ⟨9, 166, 0, 3882355, 4410000, 0, 0, 0⟩]
private def mask_g10_3_9 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (330676, 49758435, 15912405, 8972121803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_9 : checkProfileCanon true 9 10 3 ivs_g10_3_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_9) (mask := mask_g10_3_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_9_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_10_9 : statsWU 264 74 39 = (329232, 49375775, 15841402, 8870716903) := by decide +kernel
private def ivs_g10_3_10 : List AQInterval := [⟨9, 236, 3, 1285451, 2535759, 52707048516, 52318846830, 0⟩, ⟨9, 227, 2, 2535760, 4140332, 116319421356, 116066610168, 0⟩, ⟨9, 164, 0, 4140333, 4410000, 0, 0, 0⟩]
private def mask_g10_3_10 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (329232, 49375775, 15841402, 8870716903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_10 : checkProfileCanon true 10 10 3 ivs_g10_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_10) (mask := mask_g10_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_10_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_11_9 : statsWU 263 74 39 = (327788, 48994559, 15770399, 8770075879) := by decide +kernel
private def ivs_g10_3_11 : List AQInterval := [⟨9, 234, 3, 1416522, 2447639, 51025059034, 50641366871, 0⟩, ⟨9, 221, 2, 2447640, 3481317, 119759436072, 119511784296, 0⟩, ⟨9, 183, 0, 3481318, 4410000, 366776000000, 366703194964, 0⟩]
private def mask_g10_3_11 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (327788, 48994559, 15770399, 8770075879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_11 : checkProfileCanon true 11 10 3 ivs_g10_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_11) (mask := mask_g10_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_11_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_12_9 : statsWU 262 74 39 = (326344, 48614787, 15699396, 8670195843) := by decide +kernel
private def ivs_g10_3_12 : List AQInterval := [⟨9, 237, 3, 1547593, 2617047, 39473059034, 39091659943, 0⟩, ⟨9, 225, 2, 2617048, 3862774, 113687428704, 113438057124, 0⟩, ⟨9, 179, 0, 3862775, 4410000, 349448000000, 349378634572, 0⟩]
private def mask_g10_3_12 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (326344, 48614787, 15699396, 8670195843)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_12 : checkProfileCanon true 12 10 3 ivs_g10_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_12) (mask := mask_g10_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_12_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_13_9 : statsWU 261 74 39 = (324900, 48236459, 15628393, 8571073907) := by decide +kernel
private def ivs_g10_3_13 : List AQInterval := [⟨9, 240, 3, 1678664, 2772108, 27921059034, 27541953015, 0⟩, ⟨9, 228, 2, 2772109, 4141376, 106333425027, 106084053447, 0⟩, ⟨9, 177, 0, 4141377, 4410000, 0, 0, 0⟩]
private def mask_g10_3_13 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (324900, 48236459, 15628393, 8571073907)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_13 : checkProfileCanon true 13 10 3 ivs_g10_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_13) (mask := mask_g10_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_13_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_14_9 : statsWU 260 74 39 = (323456, 47859575, 15557390, 8472707183) := by decide +kernel
private def ivs_g10_3_14 : List AQInterval := [⟨9, 242, 3, 1809735, 2917928, 15747064328, 15372476566, 0⟩, ⟨9, 231, 2, 2917929, 4409785, 98991421356, 98742049776, 0⟩, ⟨9, 174, 0, 4409786, 4410000, 0, 0, 0⟩]
private def mask_g10_3_14 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (323456, 47859575, 15557390, 8472707183)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_14 : checkProfileCanon true 14 10 3 ivs_g10_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_14) (mask := mask_g10_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_14_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_15_9 : statsWU 259 74 39 = (322012, 47484135, 15486387, 8375092783) := by decide +kernel
private def ivs_g10_3_15 : List AQInterval := [⟨9, 241, 3, 1940806, 2821275, 14827069644, 14454774954, 0⟩, ⟨9, 227, 2, 2821276, 3961743, 105023428704, 104775776928, 0⟩, ⟨9, 205, 1, 3961744, 4410000, 191917739291, 191776142095, 0⟩]
private def mask_g10_3_15 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (322012, 47484135, 15486387, 8375092783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_15 : checkProfileCanon true 15 10 3 ivs_g10_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_15) (mask := mask_g10_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_15_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_16_9 : statsWU 258 74 39 = (320568, 47110139, 15415384, 8278227819) := by decide +kernel
private def ivs_g10_3_16 : List AQInterval := [⟨9, 243, 3, 2071877, 2956856, 2697074981, 2329306885, 0⟩, ⟨9, 230, 2, 2956857, 4252998, 97669425027, 97421773251, 0⟩, ⟨9, 185, 0, 4252999, 4410000, 361000000000, 360928341500, 0⟩]
private def mask_g10_3_16 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (320568, 47110139, 15415384, 8278227819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_16 : checkProfileCanon true 16 10 3 ivs_g10_3_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_16) (mask := mask_g10_3_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_16_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_17_6 : statsWU 229 63 31 = (209616, 27209600, 8583168, 4238650768) := by decide +kernel
private theorem hst_g10_3_17_9 : statsWU 257 74 39 = (319124, 46737587, 15344381, 8182109403) := by decide +kernel
private def ivs_g10_3_17 : List AQInterval := [⟨9, 242, 3, 2202948, 2857133, 0, 0, 0⟩, ⟨6, 215, 2, 2857134, 4313650, 42807585814, 42634656584, 0⟩, ⟨9, 189, 0, 4313651, 4410000, 369664000000, 369590621696, 0⟩]
private def mask_g10_3_17 (i : Nat) : Bool := (i == 6) || ((i == 9))
private def pSt_g10_3_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (209616, 27209600, 8583168, 4238650768)
  | 9 => (319124, 46737587, 15344381, 8182109403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_17 : checkProfileCanon true 17 10 3 ivs_g10_3_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_17) (mask := mask_g10_3_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_6.symm | inr hi => subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_17_6.symm | inr hi => subst hi; exact hst_g10_3_17_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_18_6 : statsWU 228 63 31 = (208560, 26967776, 8538992, 4183273072) := by decide +kernel
private theorem hst_g10_3_18_9 : statsWU 256 74 39 = (317680, 46366479, 15273378, 8086734647) := by decide +kernel
private def ivs_g10_3_18 : List AQInterval := [⟨9, 244, 3, 2334019, 2752449, 0, 0, 0⟩, ⟨6, 214, 2, 2752450, 4221573, 41975588566, 41803917032, 0⟩, ⟨9, 210, 1, 4221574, 4410000, 194453731895, 194308695091, 0⟩]
private def mask_g10_3_18 (i : Nat) : Bool := (i == 6) || ((i == 9))
private def pSt_g10_3_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (208560, 26967776, 8538992, 4183273072)
  | 9 => (317680, 46366479, 15273378, 8086734647)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_18 : checkProfileCanon true 18 10 3 ivs_g10_3_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_18) (mask := mask_g10_3_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_6.symm | inr hi => subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_18_6.symm | inr hi => subst hi; exact hst_g10_3_18_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_19_6 : statsWU 227 63 31 = (207504, 26727008, 8494816, 4128377968) := by decide +kernel
private theorem hst_g10_3_19_9 : statsWU 255 74 39 = (316236, 45996815, 15202375, 7992100663) := by decide +kernel
private def ivs_g10_3_19 : List AQInterval := [⟨9, 247, 3, 2465090, 2719182, 0, 0, 0⟩, ⟨6, 214, 2, 2719183, 4171588, 41955588566, 41783921002, 0⟩, ⟨9, 228, 2, 4171589, 4410000, 16601484129, 16393387845, 0⟩]
private def mask_g10_3_19 (i : Nat) : Bool := (i == 6) || ((i == 9))
private def pSt_g10_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (207504, 26727008, 8494816, 4128377968)
  | 9 => (316236, 45996815, 15202375, 7992100663)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_19 : checkProfileCanon true 19 10 3 ivs_g10_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_19) (mask := mask_g10_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_3_6.symm | inr hi => subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_3_19_6.symm | inr hi => subst hi; exact hst_g10_3_19_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_20_6 : statsWU 226 63 31 = (206448, 26487296, 8450640, 4073963344) := by decide +kernel
private def ivs_g10_3_20 : List AQInterval := [⟨6, 213, 2, 2596161, 3903064, 48995585814, 48821428266, 0⟩, ⟨6, 211, 2, 3903065, 4410000, 0, 0, 0⟩]
private def mask_g10_3_20 (i : Nat) : Bool := (i == 6)
private def pSt_g10_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (206448, 26487296, 8450640, 4073963344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_20 : checkProfileCanon true 20 10 3 ivs_g10_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_20) (mask := mask_g10_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_6.symm)
    (by intro i hi; unfold mask_g10_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_20_6.symm)
    (by decide +kernel)

private theorem hst_g10_3_21_6 : statsWU 225 63 31 = (205392, 26248640, 8406464, 4020027088) := by decide +kernel
private def ivs_g10_3_21 : List AQInterval := [⟨6, 216, 2, 2727232, 4134604, 43435583070, 43261439814, 0⟩, ⟨6, 212, 2, 4134605, 4410000, 0, 0, 0⟩]
private def mask_g10_3_21 (i : Nat) : Bool := (i == 6)
private def pSt_g10_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (205392, 26248640, 8406464, 4020027088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_21 : checkProfileCanon true 21 10 3 ivs_g10_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_21) (mask := mask_g10_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_6.symm)
    (by intro i hi; unfold mask_g10_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_21_6.symm)
    (by decide +kernel)

private theorem hst_g10_3_22_6 : statsWU 224 63 31 = (204336, 26011040, 8362288, 3966567088) := by decide +kernel
private def ivs_g10_3_22 : List AQInterval := [⟨6, 218, 2, 2858303, 4097998, 44855577610, 44678984864, 0⟩, ⟨6, 212, 2, 4097999, 4410000, 0, 0, 0⟩]
private def mask_g10_3_22 (i : Nat) : Bool := (i == 6)
private def pSt_g10_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (204336, 26011040, 8362288, 3966567088)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_22 : checkProfileCanon true 22 10 3 ivs_g10_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_22) (mask := mask_g10_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_6.symm)
    (by intro i hi; unfold mask_g10_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_22_6.symm)
    (by decide +kernel)

private theorem hst_g10_3_23_6 : statsWU 223 63 31 = (203280, 25774496, 8318112, 3913581232) := by decide +kernel
private def ivs_g10_3_23 : List AQInterval := [⟨6, 221, 2, 2989374, 4293539, 39269574895, 39093013115, 0⟩, ⟨6, 213, 2, 4293540, 4410000, 0, 0, 0⟩]
private def mask_g10_3_23 (i : Nat) : Bool := (i == 6)
private def pSt_g10_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (203280, 25774496, 8318112, 3913581232)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_23 : checkProfileCanon true 23 10 3 ivs_g10_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_23) (mask := mask_g10_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_6.symm)
    (by intro i hi; unfold mask_g10_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_23_6.symm)
    (by decide +kernel)

private theorem hst_g10_3_24_6 : statsWU 222 63 31 = (202224, 25539008, 8273936, 3861067408) := by decide +kernel
private def ivs_g10_3_24 : List AQInterval := [⟨6, 220, 2, 3120445, 4410000, 30673583070, 30501973071, 0⟩]
private def mask_g10_3_24 (i : Nat) : Bool := (i == 6)
private def pSt_g10_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (202224, 25539008, 8273936, 3861067408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_24 : checkProfileCanon true 24 10 3 ivs_g10_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_24) (mask := mask_g10_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_6.symm)
    (by intro i hi; unfold mask_g10_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_24_6.symm)
    (by decide +kernel)

private theorem hst_g10_3_25_6 : statsWU 221 63 31 = (201168, 25304576, 8229760, 3809023504) := by decide +kernel
private def ivs_g10_3_25 : List AQInterval := [⟨6, 218, 2, 3251516, 4410000, 21299594093, 21134220964, 0⟩]
private def mask_g10_3_25 (i : Nat) : Bool := (i == 6)
private def pSt_g10_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (201168, 25304576, 8229760, 3809023504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_25 : checkProfileCanon true 25 10 3 ivs_g10_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_25) (mask := mask_g10_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_6.symm)
    (by intro i hi; unfold mask_g10_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_25_6.symm)
    (by decide +kernel)

private theorem hst_g10_3_26_6 : statsWU 220 63 31 = (200112, 25071200, 8185584, 3757447408) := by decide +kernel
private def ivs_g10_3_26 : List AQInterval := [⟨6, 219, 2, 3382587, 4410000, 22003591326, 21836979954, 0⟩]
private def mask_g10_3_26 (i : Nat) : Bool := (i == 6)
private def pSt_g10_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (200112, 25071200, 8185584, 3757447408)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_26 : checkProfileCanon true 26 10 3 ivs_g10_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_26) (mask := mask_g10_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_6.symm)
    (by intro i hi; unfold mask_g10_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_26_6.symm)
    (by decide +kernel)

private theorem hst_g10_3_27_6 : statsWU 219 63 31 = (199056, 24838880, 8141408, 3706337008) := by decide +kernel
private def ivs_g10_3_27 : List AQInterval := [⟨6, 218, 2, 3513658, 4410000, 13425599645, 13263993649, 0⟩]
private def mask_g10_3_27 (i : Nat) : Bool := (i == 6)
private def pSt_g10_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (199056, 24838880, 8141408, 3706337008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_27 : checkProfileCanon true 27 10 3 ivs_g10_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_27) (mask := mask_g10_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_6.symm)
    (by intro i hi; unfold mask_g10_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_27_6.symm)
    (by decide +kernel)

private theorem hst_g10_3_28_9 : statsWU 246 74 39 = (303240, 42734819, 14563348, 7173253027) := by decide +kernel
private def ivs_g10_3_28 : List AQInterval := [⟨9, 238, 2, 3644729, 4410000, 62943425027, 62702666362, 0⟩]
private def mask_g10_3_28 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (303240, 42734819, 14563348, 7173253027)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_28 : checkProfileCanon true 28 10 3 ivs_g10_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_28) (mask := mask_g10_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_28_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_29_9 : statsWU 245 74 39 = (301796, 42379595, 14492345, 7085867923) := by decide +kernel
private def ivs_g10_3_29 : List AQInterval := [⟨9, 236, 2, 3775800, 4410000, 49161439762, 48929266619, 0⟩]
private def mask_g10_3_29 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (301796, 42379595, 14492345, 7085867923)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_29 : checkProfileCanon true 29 10 3 ivs_g10_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_29) (mask := mask_g10_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_29_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_30_9 : statsWU 244 74 39 = (300352, 42025815, 14421342, 6999191823) := by decide +kernel
private def ivs_g10_3_30 : List AQInterval := [⟨9, 236, 2, 3906871, 4410000, 49155439762, 48923267810, 0⟩]
private def mask_g10_3_30 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (300352, 42025815, 14421342, 6999191823)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_30 : checkProfileCanon true 30 10 3 ivs_g10_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_30) (mask := mask_g10_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_30_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_31_9 : statsWU 243 74 39 = (298908, 41673479, 14350339, 6913221839) := by decide +kernel
private def ivs_g10_3_31 : List AQInterval := [⟨9, 236, 2, 4037942, 4410000, 37947447150, 37720433022, 0⟩]
private def mask_g10_3_31 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (298908, 41673479, 14350339, 6913221839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_31 : checkProfileCanon true 31 10 3 ivs_g10_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_31) (mask := mask_g10_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_31_9.symm)
    (by decide +kernel)

private theorem hst_g10_3_32_9 : statsWU 242 74 39 = (297464, 41322587, 14279336, 6827955083) := by decide +kernel
private def ivs_g10_3_32 : List AQInterval := [⟨9, 237, 2, 4169013, 4410000, 28013450847, 27789876327, 0⟩]
private def mask_g10_3_32 (i : Nat) : Bool := (i == 9)
private def pSt_g10_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (297464, 41322587, 14279336, 6827955083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_3_32 : checkProfileCanon true 32 10 3 ivs_g10_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_3) (ySt := yStLit) (pSt := pSt_g10_3_32) (mask := mask_g10_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_3_9.symm)
    (by intro i hi; unfold mask_g10_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_3_32_9.symm)
    (by decide +kernel)

theorem groupHi_10_3_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 3 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g10_3_7, hpr_g10_3_7⟩
  | 8 => exact ⟨ivs_g10_3_8, hpr_g10_3_8⟩
  | 9 => exact ⟨ivs_g10_3_9, hpr_g10_3_9⟩
  | 10 => exact ⟨ivs_g10_3_10, hpr_g10_3_10⟩
  | 11 => exact ⟨ivs_g10_3_11, hpr_g10_3_11⟩
  | 12 => exact ⟨ivs_g10_3_12, hpr_g10_3_12⟩
  | 13 => exact ⟨ivs_g10_3_13, hpr_g10_3_13⟩
  | 14 => exact ⟨ivs_g10_3_14, hpr_g10_3_14⟩
  | 15 => exact ⟨ivs_g10_3_15, hpr_g10_3_15⟩
  | 16 => exact ⟨ivs_g10_3_16, hpr_g10_3_16⟩
  | 17 => exact ⟨ivs_g10_3_17, hpr_g10_3_17⟩
  | 18 => exact ⟨ivs_g10_3_18, hpr_g10_3_18⟩
  | 19 => exact ⟨ivs_g10_3_19, hpr_g10_3_19⟩
  | 20 => exact ⟨ivs_g10_3_20, hpr_g10_3_20⟩
  | 21 => exact ⟨ivs_g10_3_21, hpr_g10_3_21⟩
  | 22 => exact ⟨ivs_g10_3_22, hpr_g10_3_22⟩
  | 23 => exact ⟨ivs_g10_3_23, hpr_g10_3_23⟩
  | 24 => exact ⟨ivs_g10_3_24, hpr_g10_3_24⟩
  | 25 => exact ⟨ivs_g10_3_25, hpr_g10_3_25⟩
  | 26 => exact ⟨ivs_g10_3_26, hpr_g10_3_26⟩
  | 27 => exact ⟨ivs_g10_3_27, hpr_g10_3_27⟩
  | 28 => exact ⟨ivs_g10_3_28, hpr_g10_3_28⟩
  | 29 => exact ⟨ivs_g10_3_29, hpr_g10_3_29⟩
  | 30 => exact ⟨ivs_g10_3_30, hpr_g10_3_30⟩
  | 31 => exact ⟨ivs_g10_3_31, hpr_g10_3_31⟩
  | 32 => exact ⟨ivs_g10_3_32, hpr_g10_3_32⟩
  | _ + 33 => omega

private def pB_g10_4_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1053)) (.node (.leaf 2135) (.leaf 3248))) (.node (.node (.leaf 5408) (.leaf 7625)) (.node (.leaf 9900) (.leaf 13214)))) (.node (.node (.node (.leaf 16610) (.leaf 20088)) (.node (.leaf 24594) (.leaf 29204))) (.node (.node (.leaf 33917) (.leaf 39644)) (.node (.leaf 45494) (.leaf 51465))))) (.node (.node (.node (.node (.leaf 58433) (.leaf 65540)) (.node (.leaf 72783) (.leaf 81003))) (.node (.node (.leaf 89375) (.leaf 97895)) (.node (.leaf 107369) (.leaf 117005)))) (.node (.node (.node (.leaf 126798) (.leaf 137519)) (.node (.leaf 148409) (.leaf 159462))) (.node (.node (.leaf 171414) (.leaf 183539)) (.node (.leaf 195830) (.leaf 208988)))))) (.node (.node (.node (.node (.node (.leaf 222321) (.leaf 235821)) (.node (.leaf 250156) (.leaf 264666))) (.node (.node (.leaf 279345) (.leaf 294824)) (.node (.leaf 310480) (.leaf 326304)))) (.node (.node (.node (.leaf 342896) (.leaf 359664)) (.node (.leaf 376602) (.leaf 394273))) (.node (.node (.leaf 412122) (.leaf 430140)) (.node (.leaf 448859) (.leaf 467755))))) (.node (.node (.node (.node (.leaf 486822) (.leaf 506555)) (.node (.leaf 526467) (.leaf 546549))) (.node (.node (.leaf 567265) (.leaf 588159)) (.node (.leaf 609225) (.leaf 630890)))) (.node (.node (.node (.leaf 652735) (.leaf 674751)) (.node (.leaf 697334) (.leaf 720096))) (.node (.node (.leaf 743031) (.leaf 766498)) (.node (.leaf 790146) (.leaf 813966))))))) (.node (.node (.node (.node (.node (.node (.leaf 838286) (.leaf 862786)) (.node (.leaf 887460) (.leaf 912599))) (.node (.node (.leaf 937920) (.leaf 963414)) (.node (.leaf 989341) (.leaf 1015449)))) (.node (.node (.node (.leaf 1041732) (.leaf 1068413)) (.node (.leaf 1095277) (.leaf 1122315))) (.node (.node (.leaf 1149719) (.leaf 1177305)) (.node (.leaf 1205067) (.leaf 1233160))))) (.node (.node (.node (.node (.leaf 1261437) (.leaf 1289889)) (.node (.leaf 1318640) (.leaf 1347574))) (.node (.node (.leaf 1376685) (.leaf 1406060)) (.node (.leaf 1435620) (.leaf 1465356)))) (.node (.node (.node (.leaf 1495324) (.leaf 1525476)) (.node (.leaf 1555806) (.leaf 1586333))) (.node (.node (.leaf 1617046) (.leaf 1647936)) (.node (.leaf 1678991) (.leaf 1710232)))))) (.node (.node (.node (.node (.node (.leaf 1741618) (.leaf 1773169)) (.node (.leaf 1804875) (.leaf 1836726))) (.node (.node (.leaf 1868712) (.leaf 1900824)) (.node (.leaf 1933053) (.leaf 1965390)))) (.node (.node (.node (.leaf 1997827) (.leaf 2030356)) (.node (.leaf 2062969) (.leaf 2095659))) (.node (.node (.leaf 2128419) (.leaf 2161242)) (.node (.leaf 2194122) (.leaf 2227053))))) (.node (.node (.node (.node (.leaf 2260029) (.leaf 2293045)) (.node (.leaf 2326096) (.leaf 2359177))) (.node (.node (.leaf 2392284) (.leaf 2425413)) (.node (.leaf 2458560) (.leaf 2491722)))) (.node (.node (.node (.leaf 2524896) (.leaf 2558079)) (.node (.leaf 2591269) (.leaf 2624464))) (.node (.node (.leaf 2657662) (.leaf 2690862)) (.node (.leaf 2724063) (.leaf 2757264)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2790465) (.leaf 2823666)) (.node (.leaf 2856867) (.leaf 2890068))) (.node (.node (.leaf 2923269) (.leaf 2956470)) (.node (.leaf 2989671) (.leaf 3022872)))) (.node (.node (.node (.leaf 3056073) (.leaf 3089274)) (.node (.leaf 3122475) (.leaf 3155676))) (.node (.node (.leaf 3188877) (.leaf 3222078)) (.node (.leaf 3255279) (.leaf 3288480))))) (.node (.node (.node (.node (.leaf 3321681) (.leaf 3354882)) (.node (.leaf 3388083) (.leaf 3421284))) (.node (.node (.leaf 3454485) (.leaf 3487686)) (.node (.leaf 3520887) (.leaf 3554088)))) (.node (.node (.node (.leaf 3587289) (.leaf 3620490)) (.node (.leaf 3653691) (.leaf 3686892))) (.node (.node (.leaf 3720093) (.leaf 3753294)) (.node (.leaf 3786495) (.leaf 3819696)))))) (.node (.node (.node (.node (.node (.leaf 3852897) (.leaf 3886098)) (.node (.leaf 3919299) (.leaf 3952500))) (.node (.node (.leaf 3985701) (.leaf 4018902)) (.node (.leaf 4052103) (.leaf 4085304)))) (.node (.node (.node (.leaf 4118505) (.leaf 4151706)) (.node (.leaf 4184907) (.leaf 4218108))) (.node (.node (.leaf 4251309) (.leaf 4284510)) (.node (.leaf 4317711) (.leaf 4350912))))) (.node (.node (.node (.node (.leaf 4384113) (.leaf 4417314)) (.node (.leaf 4450515) (.leaf 4483716))) (.node (.node (.leaf 4516917) (.leaf 4550118)) (.node (.leaf 4583319) (.leaf 4616520)))) (.node (.node (.node (.leaf 4649721) (.leaf 4682922)) (.node (.leaf 4716123) (.leaf 4749324))) (.node (.node (.leaf 4782525) (.leaf 4815726)) (.node (.leaf 4848927) (.leaf 4882128))))))) (.node (.node (.node (.node (.node (.node (.leaf 4915329) (.leaf 4948530)) (.node (.leaf 4981731) (.leaf 5014932))) (.node (.node (.leaf 5048133) (.leaf 5081334)) (.node (.leaf 5114535) (.leaf 5147736)))) (.node (.node (.node (.leaf 5180937) (.leaf 5214138)) (.node (.leaf 5247339) (.leaf 5280540))) (.node (.node (.leaf 5313741) (.leaf 5346942)) (.node (.leaf 5380143) (.leaf 5413344))))) (.node (.node (.node (.node (.leaf 5446545) (.leaf 5479746)) (.node (.leaf 5512947) (.leaf 5546148))) (.node (.node (.leaf 5579349) (.leaf 5612550)) (.node (.leaf 5645751) (.leaf 5678952)))) (.node (.node (.node (.leaf 5712153) (.leaf 5745354)) (.node (.leaf 5778555) (.leaf 5811756))) (.node (.node (.leaf 5844957) (.leaf 5878158)) (.node (.leaf 5911359) (.leaf 5944560)))))) (.node (.node (.node (.node (.node (.leaf 5977761) (.leaf 6010962)) (.node (.leaf 6044163) (.leaf 6077364))) (.node (.node (.leaf 6110565) (.leaf 6143766)) (.node (.leaf 6176967) (.leaf 6210168)))) (.node (.node (.node (.leaf 6243369) (.leaf 6276570)) (.node (.leaf 6309771) (.leaf 6342972))) (.node (.node (.leaf 6376173) (.leaf 6409374)) (.node (.leaf 6442575) (.leaf 6475776))))) (.node (.node (.node (.node (.leaf 6508977) (.leaf 6542178)) (.node (.leaf 6575379) (.leaf 6608580))) (.node (.node (.leaf 6641781) (.leaf 6674982)) (.node (.leaf 6708183) (.leaf 6741384)))) (.node (.node (.node (.leaf 6774585) (.leaf 6807786)) (.node (.leaf 6840987) (.leaf 6874188))) (.node (.node (.leaf 6907389) (.leaf 6940590)) (.node (.leaf 6973791) (.leaf 7006992))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 7040193) (.leaf 7073394)) (.node (.leaf 7106595) (.leaf 7139796))) (.node (.node (.leaf 7172997) (.leaf 7206198)) (.node (.leaf 7239399) (.leaf 7272600)))) (.node (.node (.node (.leaf 7305801) (.leaf 7339002)) (.node (.leaf 7372203) (.leaf 7405404))) (.node (.node (.leaf 7438605) (.leaf 7471806)) (.node (.leaf 7505007) (.leaf 7538208))))) (.node (.node (.node (.node (.leaf 7571409) (.leaf 7604610)) (.node (.leaf 7637811) (.leaf 7671012))) (.node (.node (.leaf 7704213) (.leaf 7737414)) (.node (.leaf 7770615) (.leaf 7803816)))) (.node (.node (.node (.leaf 7837017) (.leaf 7870218)) (.node (.leaf 7903419) (.leaf 7936620))) (.node (.node (.leaf 7969821) (.leaf 8003022)) (.node (.leaf 8036223) (.leaf 8069424)))))) (.node (.node (.node (.node (.node (.leaf 8102625) (.leaf 8135826)) (.node (.leaf 8169027) (.leaf 8202228))) (.node (.node (.leaf 8235429) (.leaf 8268630)) (.node (.leaf 8301831) (.leaf 8335032)))) (.node (.node (.node (.leaf 8368233) (.leaf 8401434)) (.node (.leaf 8434635) (.leaf 8467836))) (.node (.node (.leaf 8501037) (.leaf 8534238)) (.node (.leaf 8567439) (.leaf 8600640))))) (.node (.node (.node (.node (.leaf 8633841) (.leaf 8667042)) (.node (.leaf 8700243) (.leaf 8733444))) (.node (.node (.leaf 8766645) (.leaf 8799846)) (.node (.leaf 8833047) (.leaf 8866248)))) (.node (.node (.node (.leaf 8899449) (.leaf 8932650)) (.node (.leaf 8965851) (.leaf 8999052))) (.node (.node (.leaf 9032253) (.leaf 9065454)) (.node (.leaf 9098655) (.leaf 9131856))))))) (.node (.node (.node (.node (.node (.node (.leaf 9165057) (.leaf 9198258)) (.node (.leaf 9231459) (.leaf 9264660))) (.node (.node (.leaf 9297861) (.leaf 9331062)) (.node (.leaf 9364263) (.leaf 9397464)))) (.node (.node (.node (.leaf 9430665) (.leaf 9463866)) (.node (.leaf 9497067) (.leaf 9530268))) (.node (.node (.leaf 9563469) (.leaf 9596670)) (.node (.leaf 9629871) (.leaf 9663072))))) (.node (.node (.node (.node (.leaf 9696273) (.leaf 9729474)) (.node (.leaf 9762675) (.leaf 9795876))) (.node (.node (.leaf 9829077) (.leaf 9862278)) (.node (.leaf 9895479) (.leaf 9928680)))) (.node (.node (.node (.leaf 9961881) (.leaf 9995082)) (.node (.leaf 10028283) (.leaf 10061484))) (.node (.node (.leaf 10094685) (.leaf 10127886)) (.node (.leaf 10161087) (.leaf 10194288)))))) (.node (.node (.node (.node (.node (.leaf 10227489) (.leaf 10260690)) (.node (.leaf 10293891) (.leaf 10327092))) (.node (.node (.leaf 10360293) (.leaf 10393494)) (.node (.leaf 10426695) (.leaf 10459896)))) (.node (.node (.node (.leaf 10493097) (.leaf 10526298)) (.node (.leaf 10559499) (.leaf 10592700))) (.node (.node (.leaf 10625901) (.leaf 10659102)) (.node (.leaf 10692303) (.leaf 10725504))))) (.node (.node (.node (.node (.leaf 10758705) (.leaf 10791906)) (.node (.leaf 10825107) (.leaf 10858308))) (.node (.node (.leaf 10891509) (.leaf 10924710)) (.node (.leaf 10957911) (.leaf 10991112)))) (.node (.node (.node (.leaf 11024313) (.leaf 11057514)) (.node (.leaf 11090715) (.leaf 11123916))) (.node (.node (.leaf 11157117) (.leaf 11190318)) (.node (.leaf 11223519) (.leaf 11256720)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 11289921) (.leaf 11323122)) (.node (.leaf 11356323) (.leaf 11389524))) (.node (.node (.leaf 11422725) (.leaf 11455926)) (.node (.leaf 11489127) (.leaf 11522328)))) (.node (.node (.node (.leaf 11555529) (.leaf 11588730)) (.node (.leaf 11621931) (.leaf 11655132))) (.node (.node (.leaf 11688333) (.leaf 11721534)) (.node (.leaf 11754735) (.leaf 11787936))))) (.node (.node (.node (.node (.leaf 11821137) (.leaf 11854338)) (.node (.leaf 11887539) (.leaf 11920740))) (.node (.node (.leaf 11953941) (.leaf 11987142)) (.node (.leaf 12020343) (.leaf 12053544)))) (.node (.node (.node (.leaf 12086745) (.leaf 12119946)) (.node (.leaf 12153147) (.leaf 12186348))) (.node (.node (.leaf 12219549) (.leaf 12252750)) (.node (.leaf 12285951) (.leaf 12319152)))))) (.node (.node (.node (.node (.node (.leaf 12352353) (.leaf 12385554)) (.node (.leaf 12418755) (.leaf 12451956))) (.node (.node (.leaf 12485157) (.leaf 12518358)) (.node (.leaf 12551559) (.leaf 12584760)))) (.node (.node (.node (.leaf 12617961) (.leaf 12651162)) (.node (.leaf 12684363) (.leaf 12717564))) (.node (.node (.leaf 12750765) (.leaf 12783966)) (.node (.leaf 12817167) (.leaf 12850368))))) (.node (.node (.node (.node (.leaf 12883569) (.leaf 12916770)) (.node (.leaf 12949971) (.leaf 12983172))) (.node (.node (.leaf 13016373) (.leaf 13049574)) (.node (.leaf 13082775) (.leaf 13115976)))) (.node (.node (.node (.leaf 13149177) (.leaf 13182378)) (.node (.leaf 13215579) (.leaf 13248780))) (.node (.node (.leaf 13281981) (.leaf 13315182)) (.node (.leaf 13348383) (.leaf 13381584))))))) (.node (.node (.node (.node (.node (.node (.leaf 13414785) (.leaf 13447986)) (.node (.leaf 13481187) (.leaf 13514388))) (.node (.node (.leaf 13547589) (.leaf 13580790)) (.node (.leaf 13613991) (.leaf 13647192)))) (.node (.node (.node (.leaf 13680393) (.leaf 13713594)) (.node (.leaf 13746795) (.leaf 13779996))) (.node (.node (.leaf 13813197) (.leaf 13846398)) (.node (.leaf 13879599) (.leaf 13912800))))) (.node (.node (.node (.node (.leaf 13946001) (.leaf 13979202)) (.node (.leaf 14012403) (.leaf 14045604))) (.node (.node (.leaf 14078805) (.leaf 14112006)) (.node (.leaf 14145207) (.leaf 14178408)))) (.node (.node (.node (.leaf 14211609) (.leaf 14244810)) (.node (.leaf 14278011) (.leaf 14311212))) (.node (.node (.leaf 14344413) (.leaf 14377614)) (.node (.leaf 14410815) (.leaf 14444016)))))) (.node (.node (.node (.node (.node (.leaf 14477217) (.leaf 14510418)) (.node (.leaf 14543619) (.leaf 14576820))) (.node (.node (.leaf 14610021) (.leaf 14643222)) (.node (.leaf 14676423) (.leaf 14709624)))) (.node (.node (.node (.leaf 14742825) (.leaf 14776026)) (.node (.leaf 14809227) (.leaf 14842428))) (.node (.node (.leaf 14875629) (.leaf 14908830)) (.node (.leaf 14942031) (.leaf 14975232))))) (.node (.node (.node (.node (.leaf 15008433) (.leaf 15041634)) (.node (.leaf 15074835) (.leaf 15108036))) (.node (.node (.leaf 15141237) (.leaf 15174438)) (.node (.leaf 15207639) (.leaf 15240840)))) (.node (.node (.node (.leaf 15274041) (.leaf 15307242)) (.node (.leaf 15340443) (.leaf 15373644))) (.node (.node (.leaf 15406845) (.leaf 15440046)) (.node (.leaf 15473247) (.leaf 15506448))))))))))
private def pT_g10_4_6 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19568) (.leaf 21942)) (.node (.leaf 24523) (.leaf 27323))) (.node (.node (.leaf 30351) (.leaf 33620)) (.node (.leaf 37139) (.leaf 40920)))) (.node (.node (.node (.leaf 44973) (.leaf 49310)) (.node (.leaf 53940) (.leaf 58876))) (.node (.node (.leaf 64127) (.leaf 69705)) (.node (.leaf 75620) (.leaf 81884))))) (.node (.node (.node (.node (.leaf 88506) (.leaf 95499)) (.node (.leaf 102872) (.leaf 110637))) (.node (.node (.leaf 118804) (.leaf 127385)) (.node (.leaf 136389) (.leaf 145829)))) (.node (.node (.node (.leaf 155714) (.leaf 166056)) (.node (.leaf 176865) (.leaf 188153))) (.node (.node (.leaf 199929) (.leaf 212206)) (.node (.leaf 224993) (.leaf 238302))))))) (.node (.node (.node (.node (.node (.node (.leaf 252143) (.leaf 266528)) (.node (.leaf 281466) (.leaf 296970))) (.node (.node (.leaf 313049) (.leaf 329715)) (.node (.leaf 346978) (.leaf 364850)))) (.node (.node (.node (.leaf 383340) (.leaf 402461)) (.node (.leaf 422222) (.leaf 442635))) (.node (.node (.leaf 463710) (.leaf 485459)) (.node (.leaf 507891) (.leaf 531019))))) (.node (.node (.node (.node (.leaf 554852) (.leaf 579402)) (.node (.leaf 604679) (.leaf 630695))) (.node (.node (.leaf 657459) (.leaf 684984)) (.node (.leaf 713279) (.leaf 742356)))) (.node (.node (.node (.leaf 772225) (.leaf 802898)) (.node (.leaf 834384) (.leaf 866696))) (.node (.node (.leaf 899843) (.leaf 933837)) (.node (.leaf 968688) (.leaf 1004407)))))) (.node (.node (.node (.node (.node (.leaf 1041004) (.leaf 1078490)) (.node (.leaf 1116875) (.leaf 1156169))) (.node (.node (.leaf 1196382) (.leaf 1237523)) (.node (.leaf 1279601) (.leaf 1322625)))) (.node (.node (.node (.leaf 1366603) (.leaf 1411543)) (.node (.leaf 1457453) (.leaf 1504340))) (.node (.node (.leaf 1552211) (.leaf 1601073)) (.node (.leaf 1650932) (.leaf 1701794))))) (.node (.node (.node (.node (.leaf 1753665) (.leaf 1806550)) (.node (.leaf 1860454) (.leaf 1915382))) (.node (.node (.leaf 1971338) (.leaf 2028326)) (.node (.leaf 2086350) (.leaf 2145413)))) (.node (.node (.node (.leaf 2205518) (.leaf 2266668)) (.node (.leaf 2328865) (.leaf 2392111))) (.node (.node (.leaf 2456408) (.leaf 2521757)) (.node (.leaf 2588159) (.leaf 2655615)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2724125) (.leaf 2793689)) (.node (.leaf 2864307) (.leaf 2935979))) (.node (.node (.leaf 3008705) (.leaf 3082485)) (.node (.leaf 3157319) (.leaf 3233207)))) (.node (.node (.node (.leaf 3310149) (.leaf 3388145)) (.node (.leaf 3467195) (.leaf 3547299))) (.node (.node (.leaf 3628457) (.leaf 3710669)) (.node (.leaf 3793935) (.leaf 3878255))))) (.node (.node (.node (.node (.leaf 3963629) (.leaf 4050057)) (.node (.leaf 4137539) (.leaf 4226075))) (.node (.node (.leaf 4315665) (.leaf 4406309)) (.node (.leaf 4498007) (.leaf 4590759)))) (.node (.node (.node (.leaf 4684565) (.leaf 4779425)) (.node (.leaf 4875339) (.leaf 4972307))) (.node (.node (.leaf 5070329) (.leaf 5169405)) (.node (.leaf 5269535) (.leaf 5370719)))))) (.node (.node (.node (.node (.node (.leaf 5472957) (.leaf 5576249)) (.node (.leaf 5680595) (.leaf 5785995))) (.node (.node (.leaf 5892449) (.leaf 5999957)) (.node (.leaf 6108519) (.leaf 6218135)))) (.node (.node (.node (.leaf 6328805) (.leaf 6440529)) (.node (.leaf 6553307) (.leaf 6667139))) (.node (.node (.leaf 6782025) (.leaf 6897965)) (.node (.leaf 7014959) (.leaf 7133007))))) (.node (.node (.node (.node (.leaf 7252109) (.leaf 7372265)) (.node (.leaf 7493475) (.leaf 7615739))) (.node (.node (.leaf 7739057) (.leaf 7863429)) (.node (.leaf 7988855) (.leaf 8115335)))) (.node (.node (.node (.leaf 8242869) (.leaf 8371457)) (.node (.leaf 8501099) (.leaf 8631795))) (.node (.node (.leaf 8763545) (.leaf 8896349)) (.node (.leaf 9030207) (.leaf 9165119))))))) (.node (.node (.node (.node (.node (.node (.leaf 9301085) (.leaf 9438105)) (.node (.leaf 9576179) (.leaf 9715307))) (.node (.node (.leaf 9855489) (.leaf 9996725)) (.node (.leaf 10139015) (.leaf 10282359)))) (.node (.node (.node (.leaf 10426757) (.leaf 10572209)) (.node (.leaf 10718715) (.leaf 10866275))) (.node (.node (.leaf 11014889) (.leaf 11164557)) (.node (.leaf 11315279) (.leaf 11467055))))) (.node (.node (.node (.node (.leaf 11619885) (.leaf 11773769)) (.node (.leaf 11928707) (.leaf 12084699))) (.node (.node (.leaf 12241745) (.leaf 12399845)) (.node (.leaf 12558999) (.leaf 12719207)))) (.node (.node (.node (.leaf 12880469) (.leaf 13042785)) (.node (.leaf 13206155) (.leaf 13370579))) (.node (.node (.leaf 13536057) (.leaf 13702589)) (.node (.leaf 13870175) (.leaf 14038815)))))) (.node (.node (.node (.node (.node (.leaf 14208509) (.leaf 14379257)) (.node (.leaf 14551059) (.leaf 14723915))) (.node (.node (.leaf 14897825) (.leaf 15072789)) (.node (.leaf 15248807) (.leaf 15425879)))) (.node (.node (.node (.leaf 15604005) (.leaf 15783185)) (.node (.leaf 15963419) (.leaf 16144707))) (.node (.node (.leaf 16327049) (.leaf 16510445)) (.node (.leaf 16694895) (.leaf 16880399))))) (.node (.node (.node (.node (.leaf 17066957) (.leaf 17254569)) (.node (.leaf 17443235) (.leaf 17632955))) (.node (.node (.leaf 17823729) (.leaf 18015557)) (.node (.leaf 18208439) (.leaf 18402375)))) (.node (.node (.node (.leaf 18597365) (.leaf 18793409)) (.node (.leaf 18990507) (.leaf 19188659))) (.node (.node (.leaf 19387865) (.leaf 19588125)) (.node (.leaf 19789439) (.leaf 19991807))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20195229) (.leaf 20399705)) (.node (.leaf 20605235) (.leaf 20811819))) (.node (.node (.leaf 21019457) (.leaf 21228149)) (.node (.leaf 21437895) (.leaf 21648695)))) (.node (.node (.node (.leaf 21860549) (.leaf 22073457)) (.node (.leaf 22287419) (.leaf 22502435))) (.node (.node (.leaf 22718505) (.leaf 22935629)) (.node (.leaf 23153807) (.leaf 23373039))))) (.node (.node (.node (.node (.leaf 23593325) (.leaf 23814665)) (.node (.leaf 24037059) (.leaf 24260507))) (.node (.node (.leaf 24485009) (.leaf 24710565)) (.node (.leaf 24937175) (.leaf 25164839)))) (.node (.node (.node (.leaf 25393557) (.leaf 25623329)) (.node (.leaf 25854155) (.leaf 26086035))) (.node (.node (.leaf 26318969) (.leaf 26552957)) (.node (.leaf 26787999) (.leaf 27024095)))))) (.node (.node (.node (.node (.node (.leaf 27261245) (.leaf 27499449)) (.node (.leaf 27738707) (.leaf 27979019))) (.node (.node (.leaf 28220385) (.leaf 28462805)) (.node (.leaf 28706279) (.leaf 28950807)))) (.node (.node (.node (.leaf 29196389) (.leaf 29443025)) (.node (.leaf 29690715) (.leaf 29939459))) (.node (.node (.leaf 30189257) (.leaf 30440109)) (.node (.leaf 30692015) (.leaf 30944975))))) (.node (.node (.node (.node (.leaf 31198989) (.leaf 31454057)) (.node (.leaf 31710179) (.leaf 31967355))) (.node (.node (.leaf 32225585) (.leaf 32484869)) (.node (.leaf 32745207) (.leaf 33006599)))) (.node (.node (.node (.leaf 33269045) (.leaf 33532545)) (.node (.leaf 33797099) (.leaf 34062707))) (.node (.node (.leaf 34329369) (.leaf 34597085)) (.node (.leaf 34865855) (.leaf 35135679))))))) (.node (.node (.node (.node (.node (.node (.leaf 35406557) (.leaf 35678489)) (.node (.leaf 35951475) (.leaf 36225515))) (.node (.node (.leaf 36500609) (.leaf 36776757)) (.node (.leaf 37053959) (.leaf 37332215)))) (.node (.node (.node (.leaf 37611525) (.leaf 37891889)) (.node (.leaf 38173307) (.leaf 38455779))) (.node (.node (.leaf 38739305) (.leaf 39023885)) (.node (.leaf 39309519) (.leaf 39596207))))) (.node (.node (.node (.node (.leaf 39883949) (.leaf 40172745)) (.node (.leaf 40462595) (.leaf 40753499))) (.node (.node (.leaf 41045457) (.leaf 41338469)) (.node (.leaf 41632535) (.leaf 41927655)))) (.node (.node (.node (.leaf 42223829) (.leaf 42521057)) (.node (.leaf 42819339) (.leaf 43118675))) (.node (.node (.leaf 43419065) (.leaf 43720509)) (.node (.leaf 44023007) (.leaf 44326559)))))) (.node (.node (.node (.node (.node (.leaf 44631165) (.leaf 44936825)) (.node (.leaf 45243539) (.leaf 45551307))) (.node (.node (.leaf 45860129) (.leaf 46170005)) (.node (.leaf 46480935) (.leaf 46792919)))) (.node (.node (.node (.leaf 47105957) (.leaf 47420049)) (.node (.leaf 47735195) (.leaf 48051395))) (.node (.node (.leaf 48368649) (.leaf 48686957)) (.node (.leaf 49006319) (.leaf 49326735))))) (.node (.node (.node (.node (.leaf 49648205) (.leaf 49970729)) (.node (.leaf 50294307) (.leaf 50618939))) (.node (.node (.leaf 50944625) (.leaf 51271365)) (.node (.leaf 51599159) (.leaf 51928007)))) (.node (.node (.node (.leaf 52257909) (.leaf 52588865)) (.node (.leaf 52920875) (.leaf 53253939))) (.node (.node (.leaf 53588057) (.leaf 53923229)) (.node (.leaf 54259455) (.leaf 54596735)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 54935069) (.leaf 55274457)) (.node (.leaf 55614899) (.leaf 55956395))) (.node (.node (.leaf 56298945) (.leaf 56642549)) (.node (.leaf 56987207) (.leaf 57332919)))) (.node (.node (.node (.leaf 57679685) (.leaf 58027505)) (.node (.leaf 58376379) (.leaf 58726307))) (.node (.node (.leaf 59077289) (.leaf 59429325)) (.node (.leaf 59782415) (.leaf 60136559))))) (.node (.node (.node (.node (.leaf 60491757) (.leaf 60848009)) (.node (.leaf 61205315) (.leaf 61563675))) (.node (.node (.leaf 61923089) (.leaf 62283557)) (.node (.leaf 62645079) (.leaf 63007655)))) (.node (.node (.node (.leaf 63371285) (.leaf 63735969)) (.node (.leaf 64101707) (.leaf 64468499))) (.node (.node (.leaf 64836345) (.leaf 65205245)) (.node (.leaf 65575199) (.leaf 65946207)))))) (.node (.node (.node (.node (.node (.leaf 66318269) (.leaf 66691385)) (.node (.leaf 67065555) (.leaf 67440779))) (.node (.node (.leaf 67817057) (.leaf 68194389)) (.node (.leaf 68572775) (.leaf 68952215)))) (.node (.node (.node (.leaf 69332709) (.leaf 69714257)) (.node (.leaf 70096859) (.leaf 70480515))) (.node (.node (.leaf 70865225) (.leaf 71250989)) (.node (.leaf 71637807) (.leaf 72025679))))) (.node (.node (.node (.node (.leaf 72414605) (.leaf 72804585)) (.node (.leaf 73195619) (.leaf 73587707))) (.node (.node (.leaf 73980849) (.leaf 74375045)) (.node (.leaf 74770295) (.leaf 75166599)))) (.node (.node (.node (.leaf 75563957) (.leaf 75962369)) (.node (.leaf 76361835) (.leaf 76762355))) (.node (.node (.leaf 77163929) (.leaf 77566557)) (.node (.leaf 77970239) (.leaf 78374975))))))) (.node (.node (.node (.node (.node (.node (.leaf 78780765) (.leaf 79187609)) (.node (.leaf 79595507) (.leaf 80004459))) (.node (.node (.leaf 80414465) (.leaf 80825525)) (.node (.leaf 81237639) (.leaf 81650807)))) (.node (.node (.node (.leaf 82065029) (.leaf 82480305)) (.node (.leaf 82896635) (.leaf 83314019))) (.node (.node (.leaf 83732457) (.leaf 84151949)) (.node (.leaf 84572495) (.leaf 84994095))))) (.node (.node (.node (.node (.leaf 85416749) (.leaf 85840457)) (.node (.leaf 86265219) (.leaf 86691035))) (.node (.node (.leaf 87117905) (.leaf 87545829)) (.node (.leaf 87974807) (.leaf 88404839)))) (.node (.node (.node (.leaf 88835925) (.leaf 89268065)) (.node (.leaf 89701259) (.leaf 90135507))) (.node (.node (.leaf 90570809) (.leaf 91007165)) (.node (.leaf 91444575) (.leaf 91883039)))))) (.node (.node (.node (.node (.node (.leaf 92322557) (.leaf 92763129)) (.node (.leaf 93204755) (.leaf 93647435))) (.node (.node (.leaf 94091169) (.leaf 94535957)) (.node (.leaf 94981799) (.leaf 95428695)))) (.node (.node (.node (.leaf 95876645) (.leaf 96325649)) (.node (.leaf 96775707) (.leaf 97226819))) (.node (.node (.leaf 97678985) (.leaf 98132205)) (.node (.leaf 98586479) (.leaf 99041807))))) (.node (.node (.node (.node (.leaf 99498189) (.leaf 99955625)) (.node (.leaf 100414115) (.leaf 100873659))) (.node (.node (.leaf 101334257) (.leaf 101795909)) (.node (.leaf 102258615) (.leaf 102722375)))) (.node (.node (.node (.leaf 103187189) (.leaf 103653057)) (.node (.leaf 104119979) (.leaf 104587955))) (.node (.node (.leaf 105056985) (.leaf 105527069)) (.node (.leaf 105998207) (.leaf 106470399))))))))))
private theorem hpT_g10_4_6 : buildWUTables 63 30 = (pB_g10_4_6, pT_g10_4_6) := by decide +kernel
private def pB_g10_4_9 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1443)) (.node (.leaf 2922) (.leaf 4436))) (.node (.node (.leaf 7389) (.leaf 10411)) (.node (.leaf 13500) (.leaf 18021)))) (.node (.node (.node (.leaf 22641) (.leaf 27357)) (.node (.leaf 33495) (.leaf 39759))) (.node (.node (.leaf 46145) (.leaf 53940)) (.node (.leaf 61885) (.leaf 69975))))) (.node (.node (.node (.node (.leaf 79458) (.leaf 89112)) (.node (.leaf 98931) (.leaf 110124))) (.node (.node (.leaf 121506) (.leaf 133070)) (.node (.leaf 145986) (.leaf 159106)))) (.node (.node (.node (.leaf 172422) (.leaf 187065)) (.node (.leaf 201924) (.leaf 216990))) (.node (.node (.leaf 233355) (.leaf 249945)) (.node (.leaf 266750) (.leaf 284823)))))) (.node (.node (.node (.node (.node (.leaf 303127) (.leaf 321651)) (.node (.leaf 341409) (.leaf 361401))) (.node (.node (.leaf 381615) (.leaf 403026)) (.node (.leaf 424671) (.leaf 446538)))) (.node (.node (.node (.leaf 469564) (.leaf 492824)) (.node (.leaf 516306) (.leaf 540909))) (.node (.node (.leaf 565746) (.leaf 590805)) (.node (.leaf 616947) (.leaf 643323))))) (.node (.node (.node (.node (.leaf 669921) (.leaf 697564)) (.node (.leaf 725441) (.leaf 753540))) (.node (.node (.leaf 782646) (.leaf 811986)) (.node (.leaf 841548) (.leaf 872079)))) (.node (.node (.node (.leaf 902844) (.leaf 933831)) (.node (.leaf 965749) (.leaf 997901))) (.node (.node (.leaf 1030275) (.leaf 1063542)) (.node (.leaf 1097043) (.leaf 1130766))))))) (.node (.node (.node (.node (.node (.node (.leaf 1165344) (.leaf 1200156)) (.node (.leaf 1235190) (.leaf 1271041))) (.node (.node (.leaf 1307126) (.leaf 1343433)) (.node (.leaf 1380519) (.leaf 1417839)))) (.node (.node (.node (.leaf 1455381) (.leaf 1493664)) (.node (.leaf 1532181) (.leaf 1570920))) (.node (.node (.leaf 1610362) (.leaf 1650038)) (.node (.leaf 1689936) (.leaf 1730499))))) (.node (.node (.node (.node (.leaf 1771296) (.leaf 1812315)) (.node (.leaf 1853961) (.leaf 1895841))) (.node (.node (.leaf 1937943) (.leaf 1980634)) (.node (.leaf 2023559) (.leaf 2066706)))) (.node (.node (.node (.leaf 2110404) (.leaf 2154336)) (.node (.leaf 2198490) (.leaf 2243157))) (.node (.node (.leaf 2288058) (.leaf 2333181)) (.node (.leaf 2378779) (.leaf 2424611)))))) (.node (.node (.node (.node (.node (.leaf 2470665) (.leaf 2517156)) (.node (.leaf 2563881) (.leaf 2610828))) (.node (.node (.leaf 2658174) (.leaf 2705754)) (.node (.leaf 2753556) (.leaf 2801719)))) (.node (.node (.node (.leaf 2850116) (.leaf 2898735)) (.node (.leaf 2947677) (.leaf 2996853))) (.node (.node (.leaf 3046251) (.leaf 3095934)) (.node (.leaf 3145851) (.leaf 3195990))))) (.node (.node (.node (.node (.leaf 3246376) (.leaf 3296996)) (.node (.leaf 3347838) (.leaf 3398890))) (.node (.node (.leaf 3450140) (.leaf 3501577)) (.node (.leaf 3553190) (.leaf 3604968)))) (.node (.node (.node (.leaf 3656901) (.leaf 3708979)) (.node (.leaf 3761192) (.leaf 3813531))) (.node (.node (.leaf 3865987) (.leaf 3918551)) (.node (.leaf 3971215) (.leaf 4023971)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4076811) (.leaf 4129728)) (.node (.leaf 4182715) (.leaf 4235765))) (.node (.node (.leaf 4288872) (.leaf 4342030)) (.node (.leaf 4395233) (.leaf 4448476)))) (.node (.node (.node (.leaf 4501754) (.leaf 4555062)) (.node (.leaf 4608396) (.leaf 4661752))) (.node (.node (.leaf 4715126) (.leaf 4768515)) (.node (.leaf 4821916) (.leaf 4875326))))) (.node (.node (.node (.node (.leaf 4928743) (.leaf 4982165)) (.node (.leaf 5035590) (.leaf 5089017))) (.node (.node (.leaf 5142445) (.leaf 5195873)) (.node (.leaf 5249301) (.leaf 5302729)))) (.node (.node (.node (.leaf 5356157) (.leaf 5409585)) (.node (.leaf 5463013) (.leaf 5516441))) (.node (.node (.leaf 5569869) (.leaf 5623297)) (.node (.leaf 5676725) (.leaf 5730153)))))) (.node (.node (.node (.node (.node (.leaf 5783581) (.leaf 5837009)) (.node (.leaf 5890437) (.leaf 5943865))) (.node (.node (.leaf 5997293) (.leaf 6050721)) (.node (.leaf 6104149) (.leaf 6157577)))) (.node (.node (.node (.leaf 6211005) (.leaf 6264433)) (.node (.leaf 6317861) (.leaf 6371289))) (.node (.node (.leaf 6424717) (.leaf 6478145)) (.node (.leaf 6531573) (.leaf 6585001))))) (.node (.node (.node (.node (.leaf 6638429) (.leaf 6691857)) (.node (.leaf 6745285) (.leaf 6798713))) (.node (.node (.leaf 6852141) (.leaf 6905569)) (.node (.leaf 6958997) (.leaf 7012425)))) (.node (.node (.node (.leaf 7065853) (.leaf 7119281)) (.node (.leaf 7172709) (.leaf 7226137))) (.node (.node (.leaf 7279565) (.leaf 7332993)) (.node (.leaf 7386421) (.leaf 7439849))))))) (.node (.node (.node (.node (.node (.node (.leaf 7493277) (.leaf 7546705)) (.node (.leaf 7600133) (.leaf 7653561))) (.node (.node (.leaf 7706989) (.leaf 7760417)) (.node (.leaf 7813845) (.leaf 7867273)))) (.node (.node (.node (.leaf 7920701) (.leaf 7974129)) (.node (.leaf 8027557) (.leaf 8080985))) (.node (.node (.leaf 8134413) (.leaf 8187841)) (.node (.leaf 8241269) (.leaf 8294697))))) (.node (.node (.node (.node (.leaf 8348125) (.leaf 8401553)) (.node (.leaf 8454981) (.leaf 8508409))) (.node (.node (.leaf 8561837) (.leaf 8615265)) (.node (.leaf 8668693) (.leaf 8722121)))) (.node (.node (.node (.leaf 8775549) (.leaf 8828977)) (.node (.leaf 8882405) (.leaf 8935833))) (.node (.node (.leaf 8989261) (.leaf 9042689)) (.node (.leaf 9096117) (.leaf 9149545)))))) (.node (.node (.node (.node (.node (.leaf 9202973) (.leaf 9256401)) (.node (.leaf 9309829) (.leaf 9363257))) (.node (.node (.leaf 9416685) (.leaf 9470113)) (.node (.leaf 9523541) (.leaf 9576969)))) (.node (.node (.node (.leaf 9630397) (.leaf 9683825)) (.node (.leaf 9737253) (.leaf 9790681))) (.node (.node (.leaf 9844109) (.leaf 9897537)) (.node (.leaf 9950965) (.leaf 10004393))))) (.node (.node (.node (.node (.leaf 10057821) (.leaf 10111249)) (.node (.leaf 10164677) (.leaf 10218105))) (.node (.node (.leaf 10271533) (.leaf 10324961)) (.node (.leaf 10378389) (.leaf 10431817)))) (.node (.node (.node (.leaf 10485245) (.leaf 10538673)) (.node (.leaf 10592101) (.leaf 10645529))) (.node (.node (.leaf 10698957) (.leaf 10752385)) (.node (.leaf 10805813) (.leaf 10859241))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10912669) (.leaf 10966097)) (.node (.leaf 11019525) (.leaf 11072953))) (.node (.node (.leaf 11126381) (.leaf 11179809)) (.node (.leaf 11233237) (.leaf 11286665)))) (.node (.node (.node (.leaf 11340093) (.leaf 11393521)) (.node (.leaf 11446949) (.leaf 11500377))) (.node (.node (.leaf 11553805) (.leaf 11607233)) (.node (.leaf 11660661) (.leaf 11714089))))) (.node (.node (.node (.node (.leaf 11767517) (.leaf 11820945)) (.node (.leaf 11874373) (.leaf 11927801))) (.node (.node (.leaf 11981229) (.leaf 12034657)) (.node (.leaf 12088085) (.leaf 12141513)))) (.node (.node (.node (.leaf 12194941) (.leaf 12248369)) (.node (.leaf 12301797) (.leaf 12355225))) (.node (.node (.leaf 12408653) (.leaf 12462081)) (.node (.leaf 12515509) (.leaf 12568937)))))) (.node (.node (.node (.node (.node (.leaf 12622365) (.leaf 12675793)) (.node (.leaf 12729221) (.leaf 12782649))) (.node (.node (.leaf 12836077) (.leaf 12889505)) (.node (.leaf 12942933) (.leaf 12996361)))) (.node (.node (.node (.leaf 13049789) (.leaf 13103217)) (.node (.leaf 13156645) (.leaf 13210073))) (.node (.node (.leaf 13263501) (.leaf 13316929)) (.node (.leaf 13370357) (.leaf 13423785))))) (.node (.node (.node (.node (.leaf 13477213) (.leaf 13530641)) (.node (.leaf 13584069) (.leaf 13637497))) (.node (.node (.leaf 13690925) (.leaf 13744353)) (.node (.leaf 13797781) (.leaf 13851209)))) (.node (.node (.node (.leaf 13904637) (.leaf 13958065)) (.node (.leaf 14011493) (.leaf 14064921))) (.node (.node (.leaf 14118349) (.leaf 14171777)) (.node (.leaf 14225205) (.leaf 14278633))))))) (.node (.node (.node (.node (.node (.node (.leaf 14332061) (.leaf 14385489)) (.node (.leaf 14438917) (.leaf 14492345))) (.node (.node (.leaf 14545773) (.leaf 14599201)) (.node (.leaf 14652629) (.leaf 14706057)))) (.node (.node (.node (.leaf 14759485) (.leaf 14812913)) (.node (.leaf 14866341) (.leaf 14919769))) (.node (.node (.leaf 14973197) (.leaf 15026625)) (.node (.leaf 15080053) (.leaf 15133481))))) (.node (.node (.node (.node (.leaf 15186909) (.leaf 15240337)) (.node (.leaf 15293765) (.leaf 15347193))) (.node (.node (.leaf 15400621) (.leaf 15454049)) (.node (.leaf 15507477) (.leaf 15560905)))) (.node (.node (.node (.leaf 15614333) (.leaf 15667761)) (.node (.leaf 15721189) (.leaf 15774617))) (.node (.node (.leaf 15828045) (.leaf 15881473)) (.node (.leaf 15934901) (.leaf 15988329)))))) (.node (.node (.node (.node (.node (.leaf 16041757) (.leaf 16095185)) (.node (.leaf 16148613) (.leaf 16202041))) (.node (.node (.leaf 16255469) (.leaf 16308897)) (.node (.leaf 16362325) (.leaf 16415753)))) (.node (.node (.node (.leaf 16469181) (.leaf 16522609)) (.node (.leaf 16576037) (.leaf 16629465))) (.node (.node (.leaf 16682893) (.leaf 16736321)) (.node (.leaf 16789749) (.leaf 16843177))))) (.node (.node (.node (.node (.leaf 16896605) (.leaf 16950033)) (.node (.leaf 17003461) (.leaf 17056889))) (.node (.node (.leaf 17110317) (.leaf 17163745)) (.node (.leaf 17217173) (.leaf 17270601)))) (.node (.node (.node (.leaf 17324029) (.leaf 17377457)) (.node (.leaf 17430885) (.leaf 17484313))) (.node (.node (.leaf 17537741) (.leaf 17591169)) (.node (.leaf 17644597) (.leaf 17698025)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17751453) (.leaf 17804881)) (.node (.leaf 17858309) (.leaf 17911737))) (.node (.node (.leaf 17965165) (.leaf 18018593)) (.node (.leaf 18072021) (.leaf 18125449)))) (.node (.node (.node (.leaf 18178877) (.leaf 18232305)) (.node (.leaf 18285733) (.leaf 18339161))) (.node (.node (.leaf 18392589) (.leaf 18446017)) (.node (.leaf 18499445) (.leaf 18552873))))) (.node (.node (.node (.node (.leaf 18606301) (.leaf 18659729)) (.node (.leaf 18713157) (.leaf 18766585))) (.node (.node (.leaf 18820013) (.leaf 18873441)) (.node (.leaf 18926869) (.leaf 18980297)))) (.node (.node (.node (.leaf 19033725) (.leaf 19087153)) (.node (.leaf 19140581) (.leaf 19194009))) (.node (.node (.leaf 19247437) (.leaf 19300865)) (.node (.leaf 19354293) (.leaf 19407721)))))) (.node (.node (.node (.node (.node (.leaf 19461149) (.leaf 19514577)) (.node (.leaf 19568005) (.leaf 19621433))) (.node (.node (.leaf 19674861) (.leaf 19728289)) (.node (.leaf 19781717) (.leaf 19835145)))) (.node (.node (.node (.leaf 19888573) (.leaf 19942001)) (.node (.leaf 19995429) (.leaf 20048857))) (.node (.node (.leaf 20102285) (.leaf 20155713)) (.node (.leaf 20209141) (.leaf 20262569))))) (.node (.node (.node (.node (.leaf 20315997) (.leaf 20369425)) (.node (.leaf 20422853) (.leaf 20476281))) (.node (.node (.leaf 20529709) (.leaf 20583137)) (.node (.leaf 20636565) (.leaf 20689993)))) (.node (.node (.node (.leaf 20743421) (.leaf 20796849)) (.node (.leaf 20850277) (.leaf 20903705))) (.node (.node (.leaf 20957133) (.leaf 21010561)) (.node (.leaf 21063989) (.leaf 21117417))))))) (.node (.node (.node (.node (.node (.node (.leaf 21170845) (.leaf 21224273)) (.node (.leaf 21277701) (.leaf 21331129))) (.node (.node (.leaf 21384557) (.leaf 21437985)) (.node (.leaf 21491413) (.leaf 21544841)))) (.node (.node (.node (.leaf 21598269) (.leaf 21651697)) (.node (.leaf 21705125) (.leaf 21758553))) (.node (.node (.leaf 21811981) (.leaf 21865409)) (.node (.leaf 21918837) (.leaf 21972265))))) (.node (.node (.node (.node (.leaf 22025693) (.leaf 22079121)) (.node (.leaf 22132549) (.leaf 22185977))) (.node (.node (.leaf 22239405) (.leaf 22292833)) (.node (.leaf 22346261) (.leaf 22399689)))) (.node (.node (.node (.leaf 22453117) (.leaf 22506545)) (.node (.leaf 22559973) (.leaf 22613401))) (.node (.node (.leaf 22666829) (.leaf 22720257)) (.node (.leaf 22773685) (.leaf 22827113)))))) (.node (.node (.node (.node (.node (.leaf 22880541) (.leaf 22933969)) (.node (.leaf 22987397) (.leaf 23040825))) (.node (.node (.leaf 23094253) (.leaf 23147681)) (.node (.leaf 23201109) (.leaf 23254537)))) (.node (.node (.node (.leaf 23307965) (.leaf 23361393)) (.node (.leaf 23414821) (.leaf 23468249))) (.node (.node (.leaf 23521677) (.leaf 23575105)) (.node (.leaf 23628533) (.leaf 23681961))))) (.node (.node (.node (.node (.leaf 23735389) (.leaf 23788817)) (.node (.leaf 23842245) (.leaf 23895673))) (.node (.node (.leaf 23949101) (.leaf 24002529)) (.node (.leaf 24055957) (.leaf 24109385)))) (.node (.node (.node (.leaf 24162813) (.leaf 24216241)) (.node (.leaf 24269669) (.leaf 24323097))) (.node (.node (.leaf 24376525) (.leaf 24429953)) (.node (.leaf 24483381) (.leaf 24536809))))))))))
private def pT_g10_4_9 : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41040)))) (.node (.node (.node (.leaf 45146) (.leaf 49550)) (.node (.leaf 54264) (.leaf 59301))) (.node (.node (.leaf 64674) (.leaf 70395)) (.node (.leaf 76477) (.leaf 82933))))) (.node (.node (.node (.node (.leaf 89775) (.leaf 97016)) (.node (.leaf 104669) (.leaf 112746))) (.node (.node (.leaf 121260) (.leaf 130224)) (.node (.leaf 139650) (.leaf 149551)))) (.node (.node (.node (.leaf 159940) (.leaf 170829)) (.node (.leaf 182231) (.leaf 194159))) (.node (.node (.leaf 206625) (.leaf 219642)) (.node (.leaf 233223) (.leaf 247380))))))) (.node (.node (.node (.node (.node (.node (.leaf 262126) (.leaf 277474)) (.node (.leaf 293436) (.leaf 310025))) (.node (.node (.leaf 327254) (.leaf 345135)) (.node (.leaf 363681) (.leaf 382905)))) (.node (.node (.node (.leaf 402819) (.leaf 423436)) (.node (.leaf 444769) (.leaf 466830))) (.node (.node (.leaf 489632) (.leaf 513188)) (.node (.leaf 537510) (.leaf 562611))))) (.node (.node (.node (.node (.leaf 588504) (.leaf 615201)) (.node (.leaf 642715) (.leaf 671059))) (.node (.node (.leaf 700245) (.leaf 730286)) (.node (.leaf 761195) (.leaf 792984)))) (.node (.node (.node (.leaf 825666) (.leaf 859254)) (.node (.leaf 893760) (.leaf 929197))) (.node (.node (.leaf 965578) (.leaf 1002915)) (.node (.leaf 1041221) (.leaf 1080509)))))) (.node (.node (.node (.node (.node (.leaf 1120791) (.leaf 1162080)) (.node (.leaf 1204389) (.leaf 1247730))) (.node (.node (.leaf 1292116) (.leaf 1337560)) (.node (.leaf 1384074) (.leaf 1431671)))) (.node (.node (.node (.leaf 1480364) (.leaf 1530165)) (.node (.leaf 1581087) (.leaf 1633143))) (.node (.node (.leaf 1686345) (.leaf 1740706)) (.node (.leaf 1796239) (.leaf 1852956))))) (.node (.node (.node (.node (.leaf 1910870) (.leaf 1969994)) (.node (.leaf 2030340) (.leaf 2091920))) (.node (.node (.leaf 2154746) (.leaf 2218829)) (.node (.leaf 2284180) (.leaf 2350810)))) (.node (.node (.node (.leaf 2418729) (.leaf 2487947)) (.node (.leaf 2558474) (.leaf 2630319))) (.node (.node (.leaf 2703491) (.leaf 2777999)) (.node (.leaf 2853851) (.leaf 2931055)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3009619) (.leaf 3089550)) (.node (.leaf 3170855) (.leaf 3253541))) (.node (.node (.leaf 3337614) (.leaf 3423080)) (.node (.leaf 3509945) (.leaf 3598214)))) (.node (.node (.node (.leaf 3687892) (.leaf 3778984)) (.node (.leaf 3871494) (.leaf 3965426))) (.node (.node (.leaf 4060784) (.leaf 4157571)) (.node (.leaf 4255790) (.leaf 4355444))))) (.node (.node (.node (.node (.leaf 4456535) (.leaf 4559065)) (.node (.leaf 4663036) (.leaf 4768449))) (.node (.node (.leaf 4875305) (.leaf 4983605)) (.node (.leaf 5093349) (.leaf 5204537)))) (.node (.node (.node (.leaf 5317169) (.leaf 5431245)) (.node (.leaf 5546765) (.leaf 5663729))) (.node (.node (.leaf 5782137) (.leaf 5901989)) (.node (.leaf 6023285) (.leaf 6146025)))))) (.node (.node (.node (.node (.node (.leaf 6270209) (.leaf 6395837)) (.node (.leaf 6522909) (.leaf 6651425))) (.node (.node (.leaf 6781385) (.leaf 6912789)) (.node (.leaf 7045637) (.leaf 7179929)))) (.node (.node (.node (.leaf 7315665) (.leaf 7452845)) (.node (.leaf 7591469) (.leaf 7731537))) (.node (.node (.leaf 7873049) (.leaf 8016005)) (.node (.leaf 8160405) (.leaf 8306249))))) (.node (.node (.node (.node (.leaf 8453537) (.leaf 8602269)) (.node (.leaf 8752445) (.leaf 8904065))) (.node (.node (.leaf 9057129) (.leaf 9211637)) (.node (.leaf 9367589) (.leaf 9524985)))) (.node (.node (.node (.leaf 9683825) (.leaf 9844109)) (.node (.leaf 10005837) (.leaf 10169009))) (.node (.node (.leaf 10333625) (.leaf 10499685)) (.node (.leaf 10667189) (.leaf 10836137))))))) (.node (.node (.node (.node (.node (.node (.leaf 11006529) (.leaf 11178365)) (.node (.leaf 11351645) (.leaf 11526369))) (.node (.node (.leaf 11702537) (.leaf 11880149)) (.node (.leaf 12059205) (.leaf 12239705)))) (.node (.node (.node (.leaf 12421649) (.leaf 12605037)) (.node (.leaf 12789869) (.leaf 12976145))) (.node (.node (.leaf 13163865) (.leaf 13353029)) (.node (.leaf 13543637) (.leaf 13735689))))) (.node (.node (.node (.node (.leaf 13929185) (.leaf 14124125)) (.node (.leaf 14320509) (.leaf 14518337))) (.node (.node (.leaf 14717609) (.leaf 14918325)) (.node (.leaf 15120485) (.leaf 15324089)))) (.node (.node (.node (.leaf 15529137) (.leaf 15735629)) (.node (.leaf 15943565) (.leaf 16152945))) (.node (.node (.leaf 16363769) (.leaf 16576037)) (.node (.leaf 16789749) (.leaf 17004905)))))) (.node (.node (.node (.node (.node (.leaf 17221505) (.leaf 17439549)) (.node (.leaf 17659037) (.leaf 17879969))) (.node (.node (.leaf 18102345) (.leaf 18326165)) (.node (.leaf 18551429) (.leaf 18778137)))) (.node (.node (.node (.leaf 19006289) (.leaf 19235885)) (.node (.leaf 19466925) (.leaf 19699409))) (.node (.node (.leaf 19933337) (.leaf 20168709)) (.node (.leaf 20405525) (.leaf 20643785))))) (.node (.node (.node (.node (.leaf 20883489) (.leaf 21124637)) (.node (.leaf 21367229) (.leaf 21611265))) (.node (.node (.leaf 21856745) (.leaf 22103669)) (.node (.leaf 22352037) (.leaf 22601849)))) (.node (.node (.node (.leaf 22853105) (.leaf 23105805)) (.node (.leaf 23359949) (.leaf 23615537))) (.node (.node (.leaf 23872569) (.leaf 24131045)) (.node (.leaf 24390965) (.leaf 24652329))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24915137) (.leaf 25179389)) (.node (.leaf 25445085) (.leaf 25712225))) (.node (.node (.leaf 25980809) (.leaf 26250837)) (.node (.leaf 26522309) (.leaf 26795225)))) (.node (.node (.node (.leaf 27069585) (.leaf 27345389)) (.node (.leaf 27622637) (.leaf 27901329))) (.node (.node (.leaf 28181465) (.leaf 28463045)) (.node (.leaf 28746069) (.leaf 29030537))))) (.node (.node (.node (.node (.leaf 29316449) (.leaf 29603805)) (.node (.leaf 29892605) (.leaf 30182849))) (.node (.node (.leaf 30474537) (.leaf 30767669)) (.node (.leaf 31062245) (.leaf 31358265)))) (.node (.node (.node (.leaf 31655729) (.leaf 31954637)) (.node (.leaf 32254989) (.leaf 32556785))) (.node (.node (.leaf 32860025) (.leaf 33164709)) (.node (.leaf 33470837) (.leaf 33778409)))))) (.node (.node (.node (.node (.node (.leaf 34087425) (.leaf 34397885)) (.node (.leaf 34709789) (.leaf 35023137))) (.node (.node (.leaf 35337929) (.leaf 35654165)) (.node (.leaf 35971845) (.leaf 36290969)))) (.node (.node (.node (.leaf 36611537) (.leaf 36933549)) (.node (.leaf 37257005) (.leaf 37581905))) (.node (.node (.leaf 37908249) (.leaf 38236037)) (.node (.leaf 38565269) (.leaf 38895945))))) (.node (.node (.node (.node (.leaf 39228065) (.leaf 39561629)) (.node (.leaf 39896637) (.leaf 40233089))) (.node (.node (.leaf 40570985) (.leaf 40910325)) (.node (.leaf 41251109) (.leaf 41593337)))) (.node (.node (.node (.leaf 41937009) (.leaf 42282125)) (.node (.leaf 42628685) (.leaf 42976689))) (.node (.node (.leaf 43326137) (.leaf 43677029)) (.node (.leaf 44029365) (.leaf 44383145))))))) (.node (.node (.node (.node (.node (.node (.leaf 44738369) (.leaf 45095037)) (.node (.leaf 45453149) (.leaf 45812705))) (.node (.node (.leaf 46173705) (.leaf 46536149)) (.node (.leaf 46900037) (.leaf 47265369)))) (.node (.node (.node (.leaf 47632145) (.leaf 48000365)) (.node (.leaf 48370029) (.leaf 48741137))) (.node (.node (.leaf 49113689) (.leaf 49487685)) (.node (.leaf 49863125) (.leaf 50240009))))) (.node (.node (.node (.node (.leaf 50618337) (.leaf 50998109)) (.node (.leaf 51379325) (.leaf 51761985))) (.node (.node (.leaf 52146089) (.leaf 52531637)) (.node (.leaf 52918629) (.leaf 53307065)))) (.node (.node (.node (.leaf 53696945) (.leaf 54088269)) (.node (.leaf 54481037) (.leaf 54875249))) (.node (.node (.leaf 55270905) (.leaf 55668005)) (.node (.leaf 56066549) (.leaf 56466537)))))) (.node (.node (.node (.node (.node (.leaf 56867969) (.leaf 57270845)) (.node (.leaf 57675165) (.leaf 58080929))) (.node (.node (.leaf 58488137) (.leaf 58896789)) (.node (.leaf 59306885) (.leaf 59718425)))) (.node (.node (.node (.leaf 60131409) (.leaf 60545837)) (.node (.leaf 60961709) (.leaf 61379025))) (.node (.node (.leaf 61797785) (.leaf 62217989)) (.node (.leaf 62639637) (.leaf 63062729))))) (.node (.node (.node (.node (.leaf 63487265) (.leaf 63913245)) (.node (.leaf 64340669) (.leaf 64769537))) (.node (.node (.leaf 65199849) (.leaf 65631605)) (.node (.leaf 66064805) (.leaf 66499449)))) (.node (.node (.node (.leaf 66935537) (.leaf 67373069)) (.node (.leaf 67812045) (.leaf 68252465))) (.node (.node (.leaf 68694329) (.leaf 69137637)) (.node (.leaf 69582389) (.leaf 70028585)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 70476225) (.leaf 70925309)) (.node (.leaf 71375837) (.leaf 71827809))) (.node (.node (.leaf 72281225) (.leaf 72736085)) (.node (.leaf 73192389) (.leaf 73650137)))) (.node (.node (.node (.leaf 74109329) (.leaf 74569965)) (.node (.leaf 75032045) (.leaf 75495569))) (.node (.node (.leaf 75960537) (.leaf 76426949)) (.node (.leaf 76894805) (.leaf 77364105))))) (.node (.node (.node (.node (.leaf 77834849) (.leaf 78307037)) (.node (.leaf 78780669) (.leaf 79255745))) (.node (.node (.leaf 79732265) (.leaf 80210229)) (.node (.leaf 80689637) (.leaf 81170489)))) (.node (.node (.node (.leaf 81652785) (.leaf 82136525)) (.node (.leaf 82621709) (.leaf 83108337))) (.node (.node (.leaf 83596409) (.leaf 84085925)) (.node (.leaf 84576885) (.leaf 85069289)))))) (.node (.node (.node (.node (.node (.leaf 85563137) (.leaf 86058429)) (.node (.leaf 86555165) (.leaf 87053345))) (.node (.node (.leaf 87552969) (.leaf 88054037)) (.node (.leaf 88556549) (.leaf 89060505)))) (.node (.node (.node (.leaf 89565905) (.leaf 90072749)) (.node (.leaf 90581037) (.leaf 91090769))) (.node (.node (.leaf 91601945) (.leaf 92114565)) (.node (.leaf 92628629) (.leaf 93144137))))) (.node (.node (.node (.node (.leaf 93661089) (.leaf 94179485)) (.node (.leaf 94699325) (.leaf 95220609))) (.node (.node (.leaf 95743337) (.leaf 96267509)) (.node (.leaf 96793125) (.leaf 97320185)))) (.node (.node (.node (.leaf 97848689) (.leaf 98378637)) (.node (.leaf 98910029) (.leaf 99442865))) (.node (.node (.leaf 99977145) (.leaf 100512869)) (.node (.leaf 101050037) (.leaf 101588649))))))) (.node (.node (.node (.node (.node (.node (.leaf 102128705) (.leaf 102670205)) (.node (.leaf 103213149) (.leaf 103757537))) (.node (.node (.leaf 104303369) (.leaf 104850645)) (.node (.leaf 105399365) (.leaf 105949529)))) (.node (.node (.node (.leaf 106501137) (.leaf 107054189)) (.node (.leaf 107608685) (.leaf 108164625))) (.node (.node (.leaf 108722009) (.leaf 109280837)) (.node (.leaf 109841109) (.leaf 110402825))))) (.node (.node (.node (.node (.leaf 110965985) (.leaf 111530589)) (.node (.leaf 112096637) (.leaf 112664129))) (.node (.node (.leaf 113233065) (.leaf 113803445)) (.node (.leaf 114375269) (.leaf 114948537)))) (.node (.node (.node (.leaf 115523249) (.leaf 116099405)) (.node (.leaf 116677005) (.leaf 117256049))) (.node (.node (.leaf 117836537) (.leaf 118418469)) (.node (.leaf 119001845) (.leaf 119586665)))))) (.node (.node (.node (.node (.node (.leaf 120172929) (.leaf 120760637)) (.node (.leaf 121349789) (.leaf 121940385))) (.node (.node (.leaf 122532425) (.leaf 123125909)) (.node (.leaf 123720837) (.leaf 124317209)))) (.node (.node (.node (.leaf 124915025) (.leaf 125514285)) (.node (.leaf 126114989) (.leaf 126717137))) (.node (.node (.leaf 127320729) (.leaf 127925765)) (.node (.leaf 128532245) (.leaf 129140169))))) (.node (.node (.node (.node (.leaf 129749537) (.leaf 130360349)) (.node (.leaf 130972605) (.leaf 131586305))) (.node (.node (.leaf 132201449) (.leaf 132818037)) (.node (.leaf 133436069) (.leaf 134055545)))) (.node (.node (.node (.leaf 134676465) (.leaf 135298829)) (.node (.leaf 135922637) (.leaf 136547889))) (.node (.node (.leaf 137174585) (.leaf 137802725)) (.node (.leaf 138432309) (.leaf 139063337))))))))))
private theorem hpT_g10_4_9 : buildWUTables 74 38 = (pB_g10_4_9, pT_g10_4_9) := by decide +kernel
private def pTbl_g10_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 6 => (pB_g10_4_6, pT_g10_4_6)
  | 9 => (pB_g10_4_9, pT_g10_4_9)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_4_6_9 : statsWU 268 74 38 = (335008, 50915079, 16125414, 9280948639) := by decide +kernel
private def ivs_g10_4_6 : List AQInterval := [⟨9, 225, 3, 761167, 2025521, 86323059034, 85932360218, 0⟩, ⟨9, 221, 2, 2025522, 3669675, 142311421356, 142053450756, 0⟩, ⟨9, 160, 0, 3669676, 4410000, 0, 0, 0⟩]
private def mask_g10_4_6 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (335008, 50915079, 16125414, 9280948639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_6 : checkProfileCanon true 6 10 4 ivs_g10_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_6) (mask := mask_g10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_6_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_7_9 : statsWU 267 74 38 = (333564, 50528087, 16054411, 9177234783) := by decide +kernel
private def ivs_g10_4_7 : List AQInterval := [⟨9, 226, 3, 892238, 1961901, 86691053763, 86298189312, 0⟩, ⟨9, 241, 3, 1961902, 3212524, 16297069644, 15924483159, 0⟩, ⟨9, 173, 0, 3212525, 4410000, 0, 0, 0⟩]
private def mask_g10_4_7 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (333564, 50528087, 16054411, 9177234783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_7 : checkProfileCanon true 7 10 4 ivs_g10_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_7) (mask := mask_g10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_7_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_8_9 : statsWU 266 74 38 = (332120, 50142539, 15983408, 9074293467) := by decide +kernel
private def ivs_g10_4_8 : List AQInterval := [⟨9, 230, 3, 1023309, 2168881, 75811048516, 75418260686, 0⟩, ⟨9, 220, 2, 2168882, 3535336, 129715432386, 129464341002, 0⟩, ⟨9, 169, 0, 3535337, 4410000, 0, 0, 0⟩]
private def mask_g10_4_8 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (332120, 50142539, 15983408, 9074293467)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_8 : checkProfileCanon true 8 10 4 ivs_g10_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_8) (mask := mask_g10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_8_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_9_9 : statsWU 265 74 38 = (330676, 49758435, 15912405, 8972121803) := by decide +kernel
private def ivs_g10_4_9 : List AQInterval := [⟨9, 233, 3, 1154380, 2359877, 64259048516, 63868553758, 0⟩, ⟨9, 224, 2, 2359878, 3882354, 123661425027, 123408613839, 0⟩, ⟨9, 166, 0, 3882355, 4410000, 0, 0, 0⟩]
private def mask_g10_4_9 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (330676, 49758435, 15912405, 8972121803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_9 : checkProfileCanon true 9 10 4 ivs_g10_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_9) (mask := mask_g10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_9_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_10_9 : statsWU 264 74 38 = (329232, 49375775, 15841402, 8870716903) := by decide +kernel
private def ivs_g10_4_10 : List AQInterval := [⟨9, 236, 3, 1285451, 2535759, 52707048516, 52318846830, 0⟩, ⟨9, 227, 2, 2535760, 4140332, 116319421356, 116066610168, 0⟩, ⟨9, 164, 0, 4140333, 4410000, 0, 0, 0⟩]
private def mask_g10_4_10 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (329232, 49375775, 15841402, 8870716903)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_10 : checkProfileCanon true 10 10 4 ivs_g10_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_10) (mask := mask_g10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_10_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_11_9 : statsWU 263 74 38 = (327788, 48994559, 15770399, 8770075879) := by decide +kernel
private def ivs_g10_4_11 : List AQInterval := [⟨9, 234, 3, 1416522, 2447639, 51025059034, 50641366871, 0⟩, ⟨9, 221, 2, 2447640, 3481317, 119759436072, 119511784296, 0⟩, ⟨9, 183, 0, 3481318, 4410000, 366776000000, 366703194964, 0⟩]
private def mask_g10_4_11 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (327788, 48994559, 15770399, 8770075879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_11 : checkProfileCanon true 11 10 4 ivs_g10_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_11) (mask := mask_g10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_11_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_12_9 : statsWU 262 74 38 = (326344, 48614787, 15699396, 8670195843) := by decide +kernel
private def ivs_g10_4_12 : List AQInterval := [⟨9, 237, 3, 1547593, 2617047, 39473059034, 39091659943, 0⟩, ⟨9, 225, 2, 2617048, 3862774, 113687428704, 113438057124, 0⟩, ⟨9, 179, 0, 3862775, 4410000, 349448000000, 349378634572, 0⟩]
private def mask_g10_4_12 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (326344, 48614787, 15699396, 8670195843)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_12 : checkProfileCanon true 12 10 4 ivs_g10_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_12) (mask := mask_g10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_12_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_13_9 : statsWU 261 74 38 = (324900, 48236459, 15628393, 8571073907) := by decide +kernel
private def ivs_g10_4_13 : List AQInterval := [⟨9, 240, 3, 1678664, 2772108, 27921059034, 27541953015, 0⟩, ⟨9, 228, 2, 2772109, 4141376, 106333425027, 106084053447, 0⟩, ⟨9, 177, 0, 4141377, 4410000, 0, 0, 0⟩]
private def mask_g10_4_13 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (324900, 48236459, 15628393, 8571073907)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_13 : checkProfileCanon true 13 10 4 ivs_g10_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_13) (mask := mask_g10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_13_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_14_9 : statsWU 260 74 38 = (323456, 47859575, 15557390, 8472707183) := by decide +kernel
private def ivs_g10_4_14 : List AQInterval := [⟨9, 242, 3, 1809735, 2917928, 15747064328, 15372476566, 0⟩, ⟨9, 231, 2, 2917929, 4409785, 98991421356, 98742049776, 0⟩, ⟨9, 174, 0, 4409786, 4410000, 0, 0, 0⟩]
private def mask_g10_4_14 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (323456, 47859575, 15557390, 8472707183)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_14 : checkProfileCanon true 14 10 4 ivs_g10_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_14) (mask := mask_g10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_14_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_15_9 : statsWU 259 74 38 = (322012, 47484135, 15486387, 8375092783) := by decide +kernel
private def ivs_g10_4_15 : List AQInterval := [⟨9, 241, 3, 1940806, 2821275, 14827069644, 14454774954, 0⟩, ⟨9, 227, 2, 2821276, 3961743, 105023428704, 104775776928, 0⟩, ⟨9, 205, 1, 3961744, 4410000, 191917739291, 191776142095, 0⟩]
private def mask_g10_4_15 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (322012, 47484135, 15486387, 8375092783)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_15 : checkProfileCanon true 15 10 4 ivs_g10_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_15) (mask := mask_g10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_15_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_16_9 : statsWU 258 74 38 = (320568, 47110139, 15415384, 8278227819) := by decide +kernel
private def ivs_g10_4_16 : List AQInterval := [⟨9, 243, 3, 2071877, 2956856, 2697074981, 2329306885, 0⟩, ⟨9, 230, 2, 2956857, 4252998, 97669425027, 97421773251, 0⟩, ⟨9, 185, 0, 4252999, 4410000, 361000000000, 360928341500, 0⟩]
private def mask_g10_4_16 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (320568, 47110139, 15415384, 8278227819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_16 : checkProfileCanon true 16 10 4 ivs_g10_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_16) (mask := mask_g10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_16_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_17_6 : statsWU 229 63 30 = (209219, 27157891, 8558356, 4230612129) := by decide +kernel
private theorem hst_g10_4_17_9 : statsWU 257 74 38 = (319124, 46737587, 15344381, 8182109403) := by decide +kernel
private def ivs_g10_4_17 : List AQInterval := [⟨9, 242, 3, 2202948, 2857133, 0, 0, 0⟩, ⟨6, 216, 2, 2857134, 4351756, 41973583070, 41799730021, 0⟩, ⟨9, 187, 0, 4351757, 4410000, 363888000000, 363815768232, 0⟩]
private def mask_g10_4_17 (i : Nat) : Bool := (i == 6) || ((i == 9))
private def pSt_g10_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (209219, 27157891, 8558356, 4230612129)
  | 9 => (319124, 46737587, 15344381, 8182109403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_17 : checkProfileCanon true 17 10 4 ivs_g10_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_17) (mask := mask_g10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_6.symm | inr hi => subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_17_6.symm | inr hi => subst hi; exact hst_g10_4_17_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_18_6 : statsWU 228 63 30 = (208165, 26916525, 8514305, 4175339315) := by decide +kernel
private theorem hst_g10_4_18_9 : statsWU 256 74 38 = (317680, 46366479, 15273378, 8086734647) := by decide +kernel
private def ivs_g10_4_18 : List AQInterval := [⟨9, 244, 3, 2334019, 2752449, 0, 0, 0⟩, ⟨6, 214, 2, 2752450, 4218426, 40337588566, 40166242175, 0⟩, ⟨9, 210, 1, 4218427, 4410000, 194453731895, 194308695091, 0⟩]
private def mask_g10_4_18 (i : Nat) : Bool := (i == 6) || ((i == 9))
private def pSt_g10_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (208165, 26916525, 8514305, 4175339315)
  | 9 => (317680, 46366479, 15273378, 8086734647)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_18 : checkProfileCanon true 18 10 4 ivs_g10_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_18) (mask := mask_g10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_6.symm | inr hi => subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_18_6.symm | inr hi => subst hi; exact hst_g10_4_18_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_19_6 : statsWU 227 63 30 = (207111, 26676213, 8470254, 4120548179) := by decide +kernel
private def ivs_g10_4_19 : List AQInterval := [⟨6, 209, 2, 2465090, 3604772, 52131591326, 51958999546, 0⟩, ⟨6, 211, 2, 3604773, 4410000, 0, 0, 0⟩]
private def mask_g10_4_19 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (207111, 26676213, 8470254, 4120548179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_19 : checkProfileCanon true 19 10 4 ivs_g10_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_19) (mask := mask_g10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_19_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_20_6 : statsWU 226 63 30 = (206057, 26436955, 8426203, 4066236613) := by decide +kernel
private def ivs_g10_4_20 : List AQInterval := [⟨6, 214, 2, 2596161, 3939834, 48097583070, 47922514407, 0⟩, ⟨6, 212, 2, 3939835, 4410000, 0, 0, 0⟩]
private def mask_g10_4_20 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (206057, 26436955, 8426203, 4066236613)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_20 : checkProfileCanon true 20 10 4 ivs_g10_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_20) (mask := mask_g10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_20_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_21_6 : statsWU 225 63 30 = (205003, 26198751, 8382152, 4012402509) := by decide +kernel
private def ivs_g10_4_21 : List AQInterval := [⟨6, 217, 2, 2727232, 4162236, 42537580335, 42362529537, 0⟩, ⟨6, 212, 2, 4162237, 4410000, 0, 0, 0⟩]
private def mask_g10_4_21 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (205003, 26198751, 8382152, 4012402509)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_21 : checkProfileCanon true 21 10 4 ivs_g10_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_21) (mask := mask_g10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_21_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_22_6 : statsWU 224 63 30 = (203949, 25961601, 8338101, 3959043759) := by decide +kernel
private def ivs_g10_4_22 : List AQInterval := [⟨6, 218, 2, 2858303, 4094317, 43169577610, 42993319535, 0⟩, ⟨6, 213, 2, 4094318, 4410000, 0, 0, 0⟩]
private def mask_g10_4_22 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (203949, 25961601, 8338101, 3959043759)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_22 : checkProfileCanon true 22 10 4 ivs_g10_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_22) (mask := mask_g10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_22_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_23_6 : statsWU 223 63 30 = (202895, 25725505, 8294050, 3906158255) := by decide +kernel
private def ivs_g10_4_23 : List AQInterval := [⟨6, 221, 2, 2989374, 4285134, 37583574895, 37407347786, 0⟩, ⟨6, 213, 2, 4285135, 4410000, 0, 0, 0⟩]
private def mask_g10_4_23 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (202895, 25725505, 8294050, 3906158255)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_23 : checkProfileCanon true 23 10 4 ivs_g10_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_23) (mask := mask_g10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_23_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_24_6 : statsWU 222 63 30 = (201841, 25490463, 8249999, 3853743889) := by decide +kernel
private def ivs_g10_4_24 : List AQInterval := [⟨6, 220, 2, 3120445, 4410000, 29035583070, 28864298214, 0⟩]
private def mask_g10_4_24 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (201841, 25490463, 8249999, 3853743889)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_24 : checkProfileCanon true 24 10 4 ivs_g10_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_24) (mask := mask_g10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_24_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_25_6 : statsWU 221 63 30 = (200787, 25256475, 8205948, 3801798553) := by decide +kernel
private def ivs_g10_4_25 : List AQInterval := [⟨6, 218, 2, 3251516, 4410000, 19721594093, 19556534197, 0⟩]
private def mask_g10_4_25 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (200787, 25256475, 8205948, 3801798553)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_25 : checkProfileCanon true 25 10 4 ivs_g10_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_25) (mask := mask_g10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_25_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_26_6 : statsWU 220 63 30 = (199733, 25023541, 8161897, 3750320139) := by decide +kernel
private def ivs_g10_4_26 : List AQInterval := [⟨6, 219, 2, 3382587, 4410000, 20413591326, 20247295569, 0⟩]
private def mask_g10_4_26 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (199733, 25023541, 8161897, 3750320139)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_26 : checkProfileCanon true 26 10 4 ivs_g10_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_26) (mask := mask_g10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_26_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_27_6 : statsWU 219 63 30 = (198679, 24791661, 8117846, 3699306539) := by decide +kernel
private def ivs_g10_4_27 : List AQInterval := [⟨6, 218, 2, 3513658, 4410000, 11883599645, 11722299736, 0⟩]
private def mask_g10_4_27 (i : Nat) : Bool := (i == 6)
private def pSt_g10_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 6 => (198679, 24791661, 8117846, 3699306539)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_27 : checkProfileCanon true 27 10 4 ivs_g10_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_27) (mask := mask_g10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_6.symm)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_27_6.symm)
    (by decide +kernel)

private theorem hst_g10_4_28_9 : statsWU 246 74 38 = (303240, 42734819, 14563348, 7173253027) := by decide +kernel
private def ivs_g10_4_28 : List AQInterval := [⟨9, 238, 2, 3644729, 4410000, 62943425027, 62702666362, 0⟩]
private def mask_g10_4_28 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (303240, 42734819, 14563348, 7173253027)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_28 : checkProfileCanon true 28 10 4 ivs_g10_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_28) (mask := mask_g10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_28_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_29_9 : statsWU 245 74 38 = (301796, 42379595, 14492345, 7085867923) := by decide +kernel
private def ivs_g10_4_29 : List AQInterval := [⟨9, 236, 2, 3775800, 4410000, 49161439762, 48929266619, 0⟩]
private def mask_g10_4_29 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (301796, 42379595, 14492345, 7085867923)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_29 : checkProfileCanon true 29 10 4 ivs_g10_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_29) (mask := mask_g10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_29_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_30_9 : statsWU 244 74 38 = (300352, 42025815, 14421342, 6999191823) := by decide +kernel
private def ivs_g10_4_30 : List AQInterval := [⟨9, 236, 2, 3906871, 4410000, 49155439762, 48923267810, 0⟩]
private def mask_g10_4_30 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (300352, 42025815, 14421342, 6999191823)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_30 : checkProfileCanon true 30 10 4 ivs_g10_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_30) (mask := mask_g10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_30_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_31_9 : statsWU 243 74 38 = (298908, 41673479, 14350339, 6913221839) := by decide +kernel
private def ivs_g10_4_31 : List AQInterval := [⟨9, 236, 2, 4037942, 4410000, 37947447150, 37720433022, 0⟩]
private def mask_g10_4_31 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (298908, 41673479, 14350339, 6913221839)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_31 : checkProfileCanon true 31 10 4 ivs_g10_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_31) (mask := mask_g10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_31_9.symm)
    (by decide +kernel)

private theorem hst_g10_4_32_9 : statsWU 242 74 38 = (297464, 41322587, 14279336, 6827955083) := by decide +kernel
private def ivs_g10_4_32 : List AQInterval := [⟨9, 237, 2, 4169013, 4410000, 28013450847, 27789876327, 0⟩]
private def mask_g10_4_32 (i : Nat) : Bool := (i == 9)
private def pSt_g10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 9 => (297464, 41322587, 14279336, 6827955083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_32 : checkProfileCanon true 32 10 4 ivs_g10_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_32) (mask := mask_g10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_9.symm)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_32_9.symm)
    (by decide +kernel)

theorem groupHi_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g10_4_6, hpr_g10_4_6⟩
  | 7 => exact ⟨ivs_g10_4_7, hpr_g10_4_7⟩
  | 8 => exact ⟨ivs_g10_4_8, hpr_g10_4_8⟩
  | 9 => exact ⟨ivs_g10_4_9, hpr_g10_4_9⟩
  | 10 => exact ⟨ivs_g10_4_10, hpr_g10_4_10⟩
  | 11 => exact ⟨ivs_g10_4_11, hpr_g10_4_11⟩
  | 12 => exact ⟨ivs_g10_4_12, hpr_g10_4_12⟩
  | 13 => exact ⟨ivs_g10_4_13, hpr_g10_4_13⟩
  | 14 => exact ⟨ivs_g10_4_14, hpr_g10_4_14⟩
  | 15 => exact ⟨ivs_g10_4_15, hpr_g10_4_15⟩
  | 16 => exact ⟨ivs_g10_4_16, hpr_g10_4_16⟩
  | 17 => exact ⟨ivs_g10_4_17, hpr_g10_4_17⟩
  | 18 => exact ⟨ivs_g10_4_18, hpr_g10_4_18⟩
  | 19 => exact ⟨ivs_g10_4_19, hpr_g10_4_19⟩
  | 20 => exact ⟨ivs_g10_4_20, hpr_g10_4_20⟩
  | 21 => exact ⟨ivs_g10_4_21, hpr_g10_4_21⟩
  | 22 => exact ⟨ivs_g10_4_22, hpr_g10_4_22⟩
  | 23 => exact ⟨ivs_g10_4_23, hpr_g10_4_23⟩
  | 24 => exact ⟨ivs_g10_4_24, hpr_g10_4_24⟩
  | 25 => exact ⟨ivs_g10_4_25, hpr_g10_4_25⟩
  | 26 => exact ⟨ivs_g10_4_26, hpr_g10_4_26⟩
  | 27 => exact ⟨ivs_g10_4_27, hpr_g10_4_27⟩
  | 28 => exact ⟨ivs_g10_4_28, hpr_g10_4_28⟩
  | 29 => exact ⟨ivs_g10_4_29, hpr_g10_4_29⟩
  | 30 => exact ⟨ivs_g10_4_30, hpr_g10_4_30⟩
  | 31 => exact ⟨ivs_g10_4_31, hpr_g10_4_31⟩
  | 32 => exact ⟨ivs_g10_4_32, hpr_g10_4_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
