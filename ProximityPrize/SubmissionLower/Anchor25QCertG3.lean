import ProximityPrize.SubmissionLower.Anchor25QCertG2

-- Quotient interpolation for agreement 179400, based on RKursatV's 70.03 checker.
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_12 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1427)) (.node (.leaf 2886) (.leaf 4384))) (.node (.node (.leaf 7298) (.leaf 10280)) (.node (.leaf 13331) (.leaf 17790)))) (.node (.node (.node (.leaf 22345) (.leaf 27001)) (.node (.leaf 33050) (.leaf 39224))) (.node (.node (.leaf 45525) (.leaf 53204)) (.node (.leaf 61032) (.leaf 69012))))) (.node (.node (.node (.node (.leaf 78351) (.leaf 87861)) (.node (.leaf 97545) (.leaf 108566))) (.node (.node (.leaf 119777) (.leaf 131181)) (.node (.leaf 143897) (.leaf 156819)))) (.node (.node (.node (.leaf 169950) (.leaf 184365)) (.node (.leaf 198999) (.leaf 213855))) (.node (.node (.leaf 229964) (.leaf 246302)) (.node (.leaf 262872) (.leaf 280661)))))) (.node (.node (.node (.node (.node (.leaf 298686) (.leaf 316950)) (.node (.leaf 336396) (.leaf 356083))) (.node (.node (.leaf 376014) (.leaf 397090)) (.node (.leaf 418410) (.leaf 439980)))) (.node (.node (.node (.leaf 462655) (.leaf 485579)) (.node (.leaf 508755) (.leaf 532999))) (.node (.node (.leaf 557492) (.leaf 582243)) (.node (.leaf 608019) (.leaf 634049))))) (.node (.node (.node (.node (.leaf 660336) (.leaf 687611)) (.node (.leaf 715137) (.leaf 742926))) (.node (.node (.leaf 771658) (.leaf 800646)) (.node (.leaf 829895) (.leaf 860050)))) (.node (.node (.node (.leaf 890458) (.leaf 921133)) (.node (.leaf 952669) (.leaf 984463))) (.node (.node (.leaf 1016522) (.leaf 1049405)) (.node (.leaf 1082543) (.leaf 1115952))))))) (.node (.node (.node (.node (.node (.node (.leaf 1150140) (.leaf 1184588)) (.node (.leaf 1219305) (.leaf 1254764))) (.node (.node (.leaf 1290480) (.leaf 1326471)) (.node (.leaf 1363159) (.leaf 1400109)))) (.node (.node (.node (.leaf 1437332) (.leaf 1475215)) (.node (.leaf 1513357) (.leaf 1551778))) (.node (.node (.leaf 1590814) (.leaf 1630114)) (.node (.leaf 1669691) (.leaf 1709846))))) (.node (.node (.node (.node (.leaf 1750262) (.leaf 1790961)) (.node (.leaf 1832193) (.leaf 1873691))) (.node (.node (.leaf 1915470) (.leaf 1957745)) (.node (.leaf 2000283) (.leaf 2043108)))) (.node (.node (.node (.leaf 2086384) (.leaf 2129928)) (.node (.leaf 2173757) (.leaf 2218000))) (.node (.node (.leaf 2262508) (.leaf 2307307)) (.node (.leaf 2352475) (.leaf 2397913)))))) (.node (.node (.node (.node (.node (.leaf 2443640) (.leaf 2489699)) (.node (.leaf 2536025) (.leaf 2582646))) (.node (.node (.leaf 2629554) (.leaf 2676734)) (.node (.leaf 2724207) (.leaf 2771930)))) (.node (.node (.node (.leaf 2819923) (.leaf 2868173)) (.node (.leaf 2916671) (.leaf 2965403))) (.node (.node (.leaf 3014391) (.leaf 3063591)) (.node (.leaf 3113024) (.leaf 3162678))))) (.node (.node (.node (.node (.leaf 3212543) (.leaf 3262606)) (.node (.leaf 3312890) (.leaf 3363350))) (.node (.node (.leaf 3414008) (.leaf 3464853)) (.node (.leaf 3515874) (.leaf 3567060)))) (.node (.node (.node (.leaf 3618401) (.leaf 3669887)) (.node (.leaf 3721508) (.leaf 3773255))) (.node (.node (.leaf 3825119) (.leaf 3877091)) (.node (.leaf 3929163) (.leaf 3981327)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4033575) (.leaf 4085900)) (.node (.leaf 4138295) (.leaf 4190753))) (.node (.node (.leaf 4243268) (.leaf 4295834)) (.node (.leaf 4348445) (.leaf 4401096)))) (.node (.node (.node (.leaf 4453782) (.leaf 4506498)) (.node (.leaf 4559240) (.leaf 4612004))) (.node (.node (.leaf 4664786) (.leaf 4717583)) (.node (.leaf 4770392) (.leaf 4823210))))) (.node (.node (.node (.node (.leaf 4876035) (.leaf 4928865)) (.node (.leaf 4981698) (.leaf 5034533))) (.node (.node (.leaf 5087369) (.leaf 5140205)) (.node (.leaf 5193041) (.leaf 5245877)))) (.node (.node (.node (.leaf 5298713) (.leaf 5351549)) (.node (.leaf 5404385) (.leaf 5457221))) (.node (.node (.leaf 5510057) (.leaf 5562893)) (.node (.leaf 5615729) (.leaf 5668565)))))) (.node (.node (.node (.node (.node (.leaf 5721401) (.leaf 5774237)) (.node (.leaf 5827073) (.leaf 5879909))) (.node (.node (.leaf 5932745) (.leaf 5985581)) (.node (.leaf 6038417) (.leaf 6091253)))) (.node (.node (.node (.leaf 6144089) (.leaf 6196925)) (.node (.leaf 6249761) (.leaf 6302597))) (.node (.node (.leaf 6355433) (.leaf 6408269)) (.node (.leaf 6461105) (.leaf 6513941))))) (.node (.node (.node (.node (.leaf 6566777) (.leaf 6619613)) (.node (.leaf 6672449) (.leaf 6725285))) (.node (.node (.leaf 6778121) (.leaf 6830957)) (.node (.leaf 6883793) (.leaf 6936629)))) (.node (.node (.node (.leaf 6989465) (.leaf 7042301)) (.node (.leaf 7095137) (.leaf 7147973))) (.node (.node (.leaf 7200809) (.leaf 7253645)) (.node (.leaf 7306481) (.leaf 7359317))))))) (.node (.node (.node (.node (.node (.node (.leaf 7412153) (.leaf 7464989)) (.node (.leaf 7517825) (.leaf 7570661))) (.node (.node (.leaf 7623497) (.leaf 7676333)) (.node (.leaf 7729169) (.leaf 7782005)))) (.node (.node (.node (.leaf 7834841) (.leaf 7887677)) (.node (.leaf 7940513) (.leaf 7993349))) (.node (.node (.leaf 8046185) (.leaf 8099021)) (.node (.leaf 8151857) (.leaf 8204693))))) (.node (.node (.node (.node (.leaf 8257529) (.leaf 8310365)) (.node (.leaf 8363201) (.leaf 8416037))) (.node (.node (.leaf 8468873) (.leaf 8521709)) (.node (.leaf 8574545) (.leaf 8627381)))) (.node (.node (.node (.leaf 8680217) (.leaf 8733053)) (.node (.leaf 8785889) (.leaf 8838725))) (.node (.node (.leaf 8891561) (.leaf 8944397)) (.node (.leaf 8997233) (.leaf 9050069)))))) (.node (.node (.node (.node (.node (.leaf 9102905) (.leaf 9155741)) (.node (.leaf 9208577) (.leaf 9261413))) (.node (.node (.leaf 9314249) (.leaf 9367085)) (.node (.leaf 9419921) (.leaf 9472757)))) (.node (.node (.node (.leaf 9525593) (.leaf 9578429)) (.node (.leaf 9631265) (.leaf 9684101))) (.node (.node (.leaf 9736937) (.leaf 9789773)) (.node (.leaf 9842609) (.leaf 9895445))))) (.node (.node (.node (.node (.leaf 9948281) (.leaf 10001117)) (.node (.leaf 10053953) (.leaf 10106789))) (.node (.node (.leaf 10159625) (.leaf 10212461)) (.node (.leaf 10265297) (.leaf 10318133)))) (.node (.node (.node (.leaf 10370969) (.leaf 10423805)) (.node (.leaf 10476641) (.leaf 10529477))) (.node (.node (.leaf 10582313) (.leaf 10635149)) (.node (.leaf 10687985) (.leaf 10740821))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10793657) (.leaf 10846493)) (.node (.leaf 10899329) (.leaf 10952165))) (.node (.node (.leaf 11005001) (.leaf 11057837)) (.node (.leaf 11110673) (.leaf 11163509)))) (.node (.node (.node (.leaf 11216345) (.leaf 11269181)) (.node (.leaf 11322017) (.leaf 11374853))) (.node (.node (.leaf 11427689) (.leaf 11480525)) (.node (.leaf 11533361) (.leaf 11586197))))) (.node (.node (.node (.node (.leaf 11639033) (.leaf 11691869)) (.node (.leaf 11744705) (.leaf 11797541))) (.node (.node (.leaf 11850377) (.leaf 11903213)) (.node (.leaf 11956049) (.leaf 12008885)))) (.node (.node (.node (.leaf 12061721) (.leaf 12114557)) (.node (.leaf 12167393) (.leaf 12220229))) (.node (.node (.leaf 12273065) (.leaf 12325901)) (.node (.leaf 12378737) (.leaf 12431573)))))) (.node (.node (.node (.node (.node (.leaf 12484409) (.leaf 12537245)) (.node (.leaf 12590081) (.leaf 12642917))) (.node (.node (.leaf 12695753) (.leaf 12748589)) (.node (.leaf 12801425) (.leaf 12854261)))) (.node (.node (.node (.leaf 12907097) (.leaf 12959933)) (.node (.leaf 13012769) (.leaf 13065605))) (.node (.node (.leaf 13118441) (.leaf 13171277)) (.node (.leaf 13224113) (.leaf 13276949))))) (.node (.node (.node (.node (.leaf 13329785) (.leaf 13382621)) (.node (.leaf 13435457) (.leaf 13488293))) (.node (.node (.leaf 13541129) (.leaf 13593965)) (.node (.leaf 13646801) (.leaf 13699637)))) (.node (.node (.node (.leaf 13752473) (.leaf 13805309)) (.node (.leaf 13858145) (.leaf 13910981))) (.node (.node (.leaf 13963817) (.leaf 14016653)) (.node (.leaf 14069489) (.leaf 14122325))))))) (.node (.node (.node (.node (.node (.node (.leaf 14175161) (.leaf 14227997)) (.node (.leaf 14280833) (.leaf 14333669))) (.node (.node (.leaf 14386505) (.leaf 14439341)) (.node (.leaf 14492177) (.leaf 14545013)))) (.node (.node (.node (.leaf 14597849) (.leaf 14650685)) (.node (.leaf 14703521) (.leaf 14756357))) (.node (.node (.leaf 14809193) (.leaf 14862029)) (.node (.leaf 14914865) (.leaf 14967701))))) (.node (.node (.node (.node (.leaf 15020537) (.leaf 15073373)) (.node (.leaf 15126209) (.leaf 15179045))) (.node (.node (.leaf 15231881) (.leaf 15284717)) (.node (.leaf 15337553) (.leaf 15390389)))) (.node (.node (.node (.leaf 15443225) (.leaf 15496061)) (.node (.leaf 15548897) (.leaf 15601733))) (.node (.node (.leaf 15654569) (.leaf 15707405)) (.node (.leaf 15760241) (.leaf 15813077)))))) (.node (.node (.node (.node (.node (.leaf 15865913) (.leaf 15918749)) (.node (.leaf 15971585) (.leaf 16024421))) (.node (.node (.leaf 16077257) (.leaf 16130093)) (.node (.leaf 16182929) (.leaf 16235765)))) (.node (.node (.node (.leaf 16288601) (.leaf 16341437)) (.node (.leaf 16394273) (.leaf 16447109))) (.node (.node (.leaf 16499945) (.leaf 16552781)) (.node (.leaf 16605617) (.leaf 16658453))))) (.node (.node (.node (.node (.leaf 16711289) (.leaf 16764125)) (.node (.leaf 16816961) (.leaf 16869797))) (.node (.node (.leaf 16922633) (.leaf 16975469)) (.node (.leaf 17028305) (.leaf 17081141)))) (.node (.node (.node (.leaf 17133977) (.leaf 17186813)) (.node (.leaf 17239649) (.leaf 17292485))) (.node (.node (.leaf 17345321) (.leaf 17398157)) (.node (.leaf 17450993) (.leaf 17503829)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17556665) (.leaf 17609501)) (.node (.leaf 17662337) (.leaf 17715173))) (.node (.node (.leaf 17768009) (.leaf 17820845)) (.node (.leaf 17873681) (.leaf 17926517)))) (.node (.node (.node (.leaf 17979353) (.leaf 18032189)) (.node (.leaf 18085025) (.leaf 18137861))) (.node (.node (.leaf 18190697) (.leaf 18243533)) (.node (.leaf 18296369) (.leaf 18349205))))) (.node (.node (.node (.node (.leaf 18402041) (.leaf 18454877)) (.node (.leaf 18507713) (.leaf 18560549))) (.node (.node (.leaf 18613385) (.leaf 18666221)) (.node (.leaf 18719057) (.leaf 18771893)))) (.node (.node (.node (.leaf 18824729) (.leaf 18877565)) (.node (.leaf 18930401) (.leaf 18983237))) (.node (.node (.leaf 19036073) (.leaf 19088909)) (.node (.leaf 19141745) (.leaf 19194581)))))) (.node (.node (.node (.node (.node (.leaf 19247417) (.leaf 19300253)) (.node (.leaf 19353089) (.leaf 19405925))) (.node (.node (.leaf 19458761) (.leaf 19511597)) (.node (.leaf 19564433) (.leaf 19617269)))) (.node (.node (.node (.leaf 19670105) (.leaf 19722941)) (.node (.leaf 19775777) (.leaf 19828613))) (.node (.node (.leaf 19881449) (.leaf 19934285)) (.node (.leaf 19987121) (.leaf 20039957))))) (.node (.node (.node (.node (.leaf 20092793) (.leaf 20145629)) (.node (.leaf 20198465) (.leaf 20251301))) (.node (.node (.leaf 20304137) (.leaf 20356973)) (.node (.leaf 20409809) (.leaf 20462645)))) (.node (.node (.node (.leaf 20515481) (.leaf 20568317)) (.node (.leaf 20621153) (.leaf 20673989))) (.node (.node (.leaf 20726825) (.leaf 20779661)) (.node (.leaf 20832497) (.leaf 20885333))))))) (.node (.node (.node (.node (.node (.node (.leaf 20938169) (.leaf 20991005)) (.node (.leaf 21043841) (.leaf 21096677))) (.node (.node (.leaf 21149513) (.leaf 21202349)) (.node (.leaf 21255185) (.leaf 21308021)))) (.node (.node (.node (.leaf 21360857) (.leaf 21413693)) (.node (.leaf 21466529) (.leaf 21519365))) (.node (.node (.leaf 21572201) (.leaf 21625037)) (.node (.leaf 21677873) (.leaf 21730709))))) (.node (.node (.node (.node (.leaf 21783545) (.leaf 21836381)) (.node (.leaf 21889217) (.leaf 21942053))) (.node (.node (.leaf 21994889) (.leaf 22047725)) (.node (.leaf 22100561) (.leaf 22153397)))) (.node (.node (.node (.leaf 22206233) (.leaf 22259069)) (.node (.leaf 22311905) (.leaf 22364741))) (.node (.node (.leaf 22417577) (.leaf 22470413)) (.node (.leaf 22523249) (.leaf 22576085)))))) (.node (.node (.node (.node (.node (.leaf 22628921) (.leaf 22681757)) (.node (.leaf 22734593) (.leaf 22787429))) (.node (.node (.leaf 22840265) (.leaf 22893101)) (.node (.leaf 22945937) (.leaf 22998773)))) (.node (.node (.node (.leaf 23051609) (.leaf 23104445)) (.node (.leaf 23157281) (.leaf 23210117))) (.node (.node (.leaf 23262953) (.leaf 23315789)) (.node (.leaf 23368625) (.leaf 23421461))))) (.node (.node (.node (.node (.leaf 23474297) (.leaf 23527133)) (.node (.leaf 23579969) (.leaf 23632805))) (.node (.node (.leaf 23685641) (.leaf 23738477)) (.node (.leaf 23791313) (.leaf 23844149)))) (.node (.node (.node (.leaf 23896985) (.leaf 23949821)) (.node (.leaf 24002657) (.leaf 24055493))) (.node (.node (.leaf 24108329) (.leaf 24161165)) (.node (.leaf 24214001) (.leaf 24266837))))))))))
private def pT_12 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27338))) (.node (.node (.leaf 30378) (.leaf 33662)) (.node (.leaf 37203) (.leaf 41011)))) (.node (.node (.node (.leaf 45100) (.leaf 49480)) (.node (.leaf 54165) (.leaf 59165))) (.node (.node (.leaf 64495) (.leaf 70164)) (.node (.leaf 76188) (.leaf 82576))))) (.node (.node (.node (.node (.leaf 89344) (.leaf 96501)) (.node (.leaf 104064) (.leaf 112041))) (.node (.node (.leaf 120449) (.leaf 129297)) (.node (.leaf 138601) (.leaf 148370)))) (.node (.node (.node (.leaf 158621) (.leaf 169362)) (.node (.leaf 180610) (.leaf 192374))) (.node (.node (.leaf 204670) (.leaf 217507)) (.node (.leaf 230902) (.leaf 244863))))))) (.node (.node (.node (.node (.node (.node (.leaf 259407) (.leaf 274543)) (.node (.leaf 290287) (.leaf 306648))) (.node (.node (.leaf 323643) (.leaf 341280)) (.node (.leaf 359576) (.leaf 378540)))) (.node (.node (.node (.leaf 398188) (.leaf 418529)) (.node (.leaf 439580) (.leaf 461349))) (.node (.node (.leaf 483853) (.leaf 507101)) (.node (.leaf 531109) (.leaf 555886))))) (.node (.node (.node (.node (.leaf 581449) (.leaf 607806)) (.node (.leaf 634974) (.leaf 662962))) (.node (.node (.leaf 691786) (.leaf 721455)) (.node (.leaf 751986) (.leaf 783387)))) (.node (.node (.node (.leaf 815675) (.leaf 848859)) (.node (.leaf 882955) (.leaf 917972))) (.node (.node (.leaf 953927) (.leaf 990828)) (.node (.leaf 1028692) (.leaf 1067528)))))) (.node (.node (.node (.node (.node (.leaf 1107352) (.leaf 1148173)) (.node (.leaf 1190008) (.leaf 1232865))) (.node (.node (.leaf 1276761) (.leaf 1321705)) (.node (.leaf 1367713) (.leaf 1414794)))) (.node (.node (.node (.leaf 1462964) (.leaf 1512232)) (.node (.leaf 1562613) (.leaf 1614117))) (.node (.node (.leaf 1666758) (.leaf 1720546)) (.node (.leaf 1775495) (.leaf 1831615))))) (.node (.node (.node (.node (.leaf 1888919) (.leaf 1947418)) (.node (.leaf 2007124) (.leaf 2068048))) (.node (.node (.leaf 2130202) (.leaf 2193597)) (.node (.leaf 2258244) (.leaf 2324154)))) (.node (.node (.node (.leaf 2391337) (.leaf 2459803)) (.node (.leaf 2529562) (.leaf 2600623))) (.node (.node (.leaf 2672995) (.leaf 2746687)) (.node (.leaf 2821707) (.leaf 2898063)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2975763) (.leaf 3054814)) (.node (.leaf 3135223) (.leaf 3216997))) (.node (.node (.leaf 3300142) (.leaf 3384664)) (.node (.leaf 3470569) (.leaf 3557862)))) (.node (.node (.node (.leaf 3646548) (.leaf 3736632)) (.node (.leaf 3828118) (.leaf 3921010))) (.node (.node (.leaf 4015312) (.leaf 4111027)) (.node (.leaf 4208158) (.leaf 4306708))))) (.node (.node (.node (.node (.leaf 4406679) (.leaf 4508073)) (.node (.leaf 4610892) (.leaf 4715137))) (.node (.node (.leaf 4820809) (.leaf 4927909)) (.node (.leaf 5036437) (.leaf 5146393)))) (.node (.node (.node (.leaf 5257777) (.leaf 5370589)) (.node (.leaf 5484829) (.leaf 5600497))) (.node (.node (.leaf 5717593) (.leaf 5836117)) (.node (.leaf 5956069) (.leaf 6077449)))))) (.node (.node (.node (.node (.node (.leaf 6200257) (.leaf 6324493)) (.node (.leaf 6450157) (.leaf 6577249))) (.node (.node (.leaf 6705769) (.leaf 6835717)) (.node (.leaf 6967093) (.leaf 7099897)))) (.node (.node (.node (.leaf 7234129) (.leaf 7369789)) (.node (.leaf 7506877) (.leaf 7645393))) (.node (.node (.leaf 7785337) (.leaf 7926709)) (.node (.leaf 8069509) (.leaf 8213737))))) (.node (.node (.node (.node (.leaf 8359393) (.leaf 8506477)) (.node (.leaf 8654989) (.leaf 8804929))) (.node (.node (.leaf 8956297) (.leaf 9109093)) (.node (.leaf 9263317) (.leaf 9418969)))) (.node (.node (.node (.leaf 9576049) (.leaf 9734557)) (.node (.leaf 9894493) (.leaf 10055857))) (.node (.node (.leaf 10218649) (.leaf 10382869)) (.node (.leaf 10548517) (.leaf 10715593))))))) (.node (.node (.node (.node (.node (.node (.leaf 10884097) (.leaf 11054029)) (.node (.leaf 11225389) (.leaf 11398177))) (.node (.node (.leaf 11572393) (.leaf 11748037)) (.node (.leaf 11925109) (.leaf 12103609)))) (.node (.node (.node (.leaf 12283537) (.leaf 12464893)) (.node (.leaf 12647677) (.leaf 12831889))) (.node (.node (.leaf 13017529) (.leaf 13204597)) (.node (.leaf 13393093) (.leaf 13583017))))) (.node (.node (.node (.node (.leaf 13774369) (.leaf 13967149)) (.node (.leaf 14161357) (.leaf 14356993))) (.node (.node (.leaf 14554057) (.leaf 14752549)) (.node (.leaf 14952469) (.leaf 15153817)))) (.node (.node (.node (.leaf 15356593) (.leaf 15560797)) (.node (.leaf 15766429) (.leaf 15973489))) (.node (.node (.leaf 16181977) (.leaf 16391893)) (.node (.leaf 16603237) (.leaf 16816009)))))) (.node (.node (.node (.node (.node (.leaf 17030209) (.leaf 17245837)) (.node (.leaf 17462893) (.leaf 17681377))) (.node (.node (.leaf 17901289) (.leaf 18122629)) (.node (.leaf 18345397) (.leaf 18569593)))) (.node (.node (.node (.leaf 18795217) (.leaf 19022269)) (.node (.leaf 19250749) (.leaf 19480657))) (.node (.node (.leaf 19711993) (.leaf 19944757)) (.node (.leaf 20178949) (.leaf 20414569))))) (.node (.node (.node (.node (.leaf 20651617) (.leaf 20890093)) (.node (.leaf 21129997) (.leaf 21371329))) (.node (.node (.leaf 21614089) (.leaf 21858277)) (.node (.leaf 22103893) (.leaf 22350937)))) (.node (.node (.node (.leaf 22599409) (.leaf 22849309)) (.node (.leaf 23100637) (.leaf 23353393))) (.node (.node (.leaf 23607577) (.leaf 23863189)) (.node (.leaf 24120229) (.leaf 24378697))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24638593) (.leaf 24899917)) (.node (.leaf 25162669) (.leaf 25426849))) (.node (.node (.leaf 25692457) (.leaf 25959493)) (.node (.leaf 26227957) (.leaf 26497849)))) (.node (.node (.node (.leaf 26769169) (.leaf 27041917)) (.node (.leaf 27316093) (.leaf 27591697))) (.node (.node (.leaf 27868729) (.leaf 28147189)) (.node (.leaf 28427077) (.leaf 28708393))))) (.node (.node (.node (.node (.leaf 28991137) (.leaf 29275309)) (.node (.leaf 29560909) (.leaf 29847937))) (.node (.node (.leaf 30136393) (.leaf 30426277)) (.node (.leaf 30717589) (.leaf 31010329)))) (.node (.node (.node (.leaf 31304497) (.leaf 31600093)) (.node (.leaf 31897117) (.leaf 32195569))) (.node (.node (.leaf 32495449) (.leaf 32796757)) (.node (.leaf 33099493) (.leaf 33403657)))))) (.node (.node (.node (.node (.node (.leaf 33709249) (.leaf 34016269)) (.node (.leaf 34324717) (.leaf 34634593))) (.node (.node (.leaf 34945897) (.leaf 35258629)) (.node (.leaf 35572789) (.leaf 35888377)))) (.node (.node (.node (.leaf 36205393) (.leaf 36523837)) (.node (.leaf 36843709) (.leaf 37165009))) (.node (.node (.leaf 37487737) (.leaf 37811893)) (.node (.leaf 38137477) (.leaf 38464489))))) (.node (.node (.node (.node (.leaf 38792929) (.leaf 39122797)) (.node (.leaf 39454093) (.leaf 39786817))) (.node (.node (.leaf 40120969) (.leaf 40456549)) (.node (.leaf 40793557) (.leaf 41131993)))) (.node (.node (.node (.leaf 41471857) (.leaf 41813149)) (.node (.leaf 42155869) (.leaf 42500017))) (.node (.node (.leaf 42845593) (.leaf 43192597)) (.node (.leaf 43541029) (.leaf 43890889))))))) (.node (.node (.node (.node (.node (.node (.leaf 44242177) (.leaf 44594893)) (.node (.leaf 44949037) (.leaf 45304609))) (.node (.node (.leaf 45661609) (.leaf 46020037)) (.node (.leaf 46379893) (.leaf 46741177)))) (.node (.node (.node (.leaf 47103889) (.leaf 47468029)) (.node (.leaf 47833597) (.leaf 48200593))) (.node (.node (.leaf 48569017) (.leaf 48938869)) (.node (.leaf 49310149) (.leaf 49682857))))) (.node (.node (.node (.node (.leaf 50056993) (.leaf 50432557)) (.node (.leaf 50809549) (.leaf 51187969))) (.node (.node (.leaf 51567817) (.leaf 51949093)) (.node (.leaf 52331797) (.leaf 52715929)))) (.node (.node (.node (.leaf 53101489) (.leaf 53488477)) (.node (.leaf 53876893) (.leaf 54266737))) (.node (.node (.leaf 54658009) (.leaf 55050709)) (.node (.leaf 55444837) (.leaf 55840393)))))) (.node (.node (.node (.node (.node (.leaf 56237377) (.leaf 56635789)) (.node (.leaf 57035629) (.leaf 57436897))) (.node (.node (.leaf 57839593) (.leaf 58243717)) (.node (.leaf 58649269) (.leaf 59056249)))) (.node (.node (.node (.leaf 59464657) (.leaf 59874493)) (.node (.leaf 60285757) (.leaf 60698449))) (.node (.node (.leaf 61112569) (.leaf 61528117)) (.node (.leaf 61945093) (.leaf 62363497))))) (.node (.node (.node (.node (.leaf 62783329) (.leaf 63204589)) (.node (.leaf 63627277) (.leaf 64051393))) (.node (.node (.leaf 64476937) (.leaf 64903909)) (.node (.leaf 65332309) (.leaf 65762137)))) (.node (.node (.node (.leaf 66193393) (.leaf 66626077)) (.node (.leaf 67060189) (.leaf 67495729))) (.node (.node (.leaf 67932697) (.leaf 68371093)) (.node (.leaf 68810917) (.leaf 69252169)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 69694849) (.leaf 70138957)) (.node (.leaf 70584493) (.leaf 71031457))) (.node (.node (.leaf 71479849) (.leaf 71929669)) (.node (.leaf 72380917) (.leaf 72833593)))) (.node (.node (.node (.leaf 73287697) (.leaf 73743229)) (.node (.leaf 74200189) (.leaf 74658577))) (.node (.node (.leaf 75118393) (.leaf 75579637)) (.node (.leaf 76042309) (.leaf 76506409))))) (.node (.node (.node (.node (.leaf 76971937) (.leaf 77438893)) (.node (.leaf 77907277) (.leaf 78377089))) (.node (.node (.leaf 78848329) (.leaf 79320997)) (.node (.leaf 79795093) (.leaf 80270617)))) (.node (.node (.node (.leaf 80747569) (.leaf 81225949)) (.node (.leaf 81705757) (.leaf 82186993))) (.node (.node (.leaf 82669657) (.leaf 83153749)) (.node (.leaf 83639269) (.leaf 84126217)))))) (.node (.node (.node (.node (.node (.leaf 84614593) (.leaf 85104397)) (.node (.leaf 85595629) (.leaf 86088289))) (.node (.node (.leaf 86582377) (.leaf 87077893)) (.node (.leaf 87574837) (.leaf 88073209)))) (.node (.node (.node (.leaf 88573009) (.leaf 89074237)) (.node (.leaf 89576893) (.leaf 90080977))) (.node (.node (.leaf 90586489) (.leaf 91093429)) (.node (.leaf 91601797) (.leaf 92111593))))) (.node (.node (.node (.node (.leaf 92622817) (.leaf 93135469)) (.node (.leaf 93649549) (.leaf 94165057))) (.node (.node (.leaf 94681993) (.leaf 95200357)) (.node (.leaf 95720149) (.leaf 96241369)))) (.node (.node (.node (.leaf 96764017) (.leaf 97288093)) (.node (.leaf 97813597) (.leaf 98340529))) (.node (.node (.leaf 98868889) (.leaf 99398677)) (.node (.leaf 99929893) (.leaf 100462537))))))) (.node (.node (.node (.node (.node (.node (.leaf 100996609) (.leaf 101532109)) (.node (.leaf 102069037) (.leaf 102607393))) (.node (.node (.leaf 103147177) (.leaf 103688389)) (.node (.leaf 104231029) (.leaf 104775097)))) (.node (.node (.node (.leaf 105320593) (.leaf 105867517)) (.node (.leaf 106415869) (.leaf 106965649))) (.node (.node (.leaf 107516857) (.leaf 108069493)) (.node (.leaf 108623557) (.leaf 109179049))))) (.node (.node (.node (.node (.leaf 109735969) (.leaf 110294317)) (.node (.leaf 110854093) (.leaf 111415297))) (.node (.node (.leaf 111977929) (.leaf 112541989)) (.node (.leaf 113107477) (.leaf 113674393)))) (.node (.node (.node (.leaf 114242737) (.leaf 114812509)) (.node (.leaf 115383709) (.leaf 115956337))) (.node (.node (.leaf 116530393) (.leaf 117105877)) (.node (.leaf 117682789) (.leaf 118261129)))))) (.node (.node (.node (.node (.node (.leaf 118840897) (.leaf 119422093)) (.node (.leaf 120004717) (.leaf 120588769))) (.node (.node (.leaf 121174249) (.leaf 121761157)) (.node (.leaf 122349493) (.leaf 122939257)))) (.node (.node (.node (.leaf 123530449) (.leaf 124123069)) (.node (.leaf 124717117) (.leaf 125312593))) (.node (.node (.leaf 125909497) (.leaf 126507829)) (.node (.leaf 127107589) (.leaf 127708777))))) (.node (.node (.node (.node (.leaf 128311393) (.leaf 128915437)) (.node (.leaf 129520909) (.leaf 130127809))) (.node (.node (.leaf 130736137) (.leaf 131345893)) (.node (.leaf 131957077) (.leaf 132569689)))) (.node (.node (.node (.leaf 133183729) (.leaf 133799197)) (.node (.leaf 134416093) (.leaf 135034417))) (.node (.node (.leaf 135654169) (.leaf 136275349)) (.node (.leaf 136897957) (.leaf 137521993))))))))))

private theorem hpT_12 : buildWUTables (W_BIG - 8) (U_BIG - 1) = (pB_12, pT_12) := by decide +kernel

private def row_12_7 : List AQInterval := [
  ⟨233, 5, 868139, 1202993, 0, 0⟩,
  ⟨229, 4, 1202994, 1475009, 223190885509, 219513532099⟩,
  ⟨238, 4, 1475010, 1885972, 111886878730, 108232489666⟩,
  ⟨244, 4, 1885973, 2158472, 0, 0⟩,
  ⟨250, 4, 2158473, 2351610, 0, 0⟩,
  ⟨240, 3, 2351611, 2697526, 287559182001, 284810336265⟩,
  ⟨202, 0, 2697527, 3480227, 0, 0⟩]

private theorem hst_12_7 : statsWU 269 74 33 = (332724, 50733151, 15928507, 9281305159) := by decide +kernel
private theorem hpr_12_7 : checkProfile yB_lit yT_lit pB_12 pT_12 7 8 1 row_12_7 = true :=
  checkProfile_of_stats yStats_276 hst_12_7 (by decide +kernel)

private def row_12_8 : List AQInterval := [
  ⟨237, 5, 995920, 1244595, 0, 0⟩,
  ⟨233, 4, 1244596, 1614801, 234406858490, 230638017881⟩,
  ⟨238, 4, 1614802, 1916297, 43878905925, 40339422285⟩,
  ⟨245, 4, 1916298, 2191010, 0, 0⟩,
  ⟨251, 4, 2191011, 2376570, 0, 0⟩,
  ⟨240, 3, 2376571, 2650884, 287559182001, 284810336265⟩,
  ⟨247, 3, 2650885, 3090222, 261319161585, 258515155065⟩,
  ⟨203, 0, 3090223, 3480227, 0, 0⟩]

private theorem hst_12_8 : statsWU 268 74 33 = (331296, 50349019, 15858654, 9177973651) := by decide +kernel
private theorem hpr_12_8 : checkProfile yB_lit yT_lit pB_12 pT_12 8 8 1 row_12_8 = true :=
  checkProfile_of_stats yStats_276 hst_12_8 (by decide +kernel)

private def row_12_9 : List AQInterval := [
  ⟨237, 4, 1123701, 1729630, 245430831780, 241571575899⟩,
  ⟨241, 4, 1729631, 2022934, 51878885509, 48270463765⟩,
  ⟨247, 4, 2022935, 2255668, 0, 0⟩,
  ⟨252, 4, 2255669, 2399309, 0, 0⟩,
  ⟨242, 3, 2399310, 2737135, 297143171775, 294357552183⟩,
  ⟨247, 3, 2737136, 3116788, 200927176884, 198196718076⟩,
  ⟨202, 0, 3116789, 3480227, 0, 0⟩]

private theorem hst_12_9 : statsWU 267 74 33 = (329868, 49966315, 15788801, 9075408979) := by decide +kernel
private theorem hpr_12_9 : checkProfile yB_lit yT_lit pB_12 pT_12 9 8 1 row_12_9 = true :=
  checkProfile_of_stats yStats_276 hst_12_9 (by decide +kernel)

private def row_12_10 : List AQInterval := [
  ⟨247, 4, 1251482, 1545400, 271830766919, 267752100779⟩,
  ⟨247, 4, 1545401, 2123764, 138510818568, 134652055194⟩,
  ⟨249, 4, 2123765, 2314706, 0, 0⟩,
  ⟨254, 4, 2314707, 2442997, 0, 0⟩,
  ⟨243, 3, 2442998, 2769982, 302039166675, 299235160155⟩,
  ⟨253, 3, 2769983, 3363889, 231111146385, 228270366009⟩,
  ⟨204, 0, 3363890, 3480227, 0, 0⟩]

private theorem hst_12_10 : statsWU 266 74 33 = (328440, 49585039, 15718948, 8973608287) := by decide +kernel
private theorem hpr_12_10 : checkProfile yB_lit yT_lit pB_12 pT_12 10 8 1 row_12_10 = true :=
  checkProfile_of_stats yStats_276 hst_12_10 (by decide +kernel)

private def row_12_11 : List AQInterval := [
  ⟨238, 4, 1379263, 1824593, 178886851780, 175118751541⟩,
  ⟨243, 4, 1824594, 2112251, 0, 0⟩,
  ⟨249, 4, 2112252, 2312026, 0, 0⟩,
  ⟨254, 4, 2312027, 2439548, 0, 0⟩,
  ⟨240, 3, 2439549, 2580511, 287559182001, 284810336265⟩,
  ⟨248, 3, 2580512, 3072262, 266383156506, 263560763058⟩,
  ⟨253, 3, 3072263, 3477220, 109535176884, 106841491932⟩,
  ⟨202, 0, 3477221, 3480227, 0, 0⟩]

private theorem hst_12_11 : statsWU 265 74 33 = (327012, 49205191, 15649095, 8872568719) := by decide +kernel
private theorem hpr_12_11 : checkProfile yB_lit yT_lit pB_12 pT_12 11 8 1 row_12_11 = true :=
  checkProfile_of_stats yStats_276 hst_12_11 (by decide +kernel)

private def row_12_12 : List AQInterval := [
  ⟨241, 4, 1507044, 1970237, 119070858490, 115348426204⟩,
  ⟨246, 4, 1970238, 2214491, 0, 0⟩,
  ⟨252, 4, 2214492, 2390275, 0, 0⟩,
  ⟨256, 4, 2390276, 2472312, 0, 0⟩,
  ⟨243, 3, 2472313, 2757674, 302039166675, 299235160155⟩,
  ⟨242, 3, 2757675, 2768615, 177607202529, 174968678361⟩,
  ⟨253, 3, 2768616, 3345959, 231079146385, 228238378885⟩,
  ⟨257, 3, 3345960, 3480227, 68663171775, 65969486823⟩]

private theorem hst_12_12 : statsWU 264 74 33 = (325584, 48826771, 15579242, 8772287419) := by decide +kernel
private theorem hpr_12_12 : checkProfile yB_lit yT_lit pB_12 pT_12 12 8 1 row_12_12 = true :=
  checkProfile_of_stats yStats_276 hst_12_12 (by decide +kernel)

private def row_12_13 : List AQInterval := [
  ⟨244, 4, 1634825, 2110274, 59270865219, 55594155609⟩,
  ⟨249, 4, 2110275, 2306725, 0, 0⟩,
  ⟨254, 4, 2306726, 2432551, 0, 0⟩,
  ⟨240, 3, 2432552, 2564754, 287559182001, 284810336265⟩,
  ⟨248, 3, 2564755, 3063657, 266351156506, 263528775934⟩,
  ⟨253, 3, 3063658, 3469778, 109535176884, 106841491932⟩,
  ⟨259, 3, 3469779, 3480227, 18143176884, 15486265788⟩]

private theorem hst_12_13 : statsWU 263 74 33 = (324156, 48449779, 15509389, 8672761531) := by decide +kernel
private theorem hpr_12_13 : checkProfile yB_lit yT_lit pB_12 pT_12 13 8 1 row_12_13 = true :=
  checkProfile_of_stats yStats_276 hst_12_13 (by decide +kernel)

private def row_12_14 : List AQInterval := [
  ⟨247, 4, 1762606, 2192426, 66318845091, 62574507510⟩,
  ⟨251, 4, 2192427, 2358671, 0, 0⟩,
  ⟨255, 4, 2358672, 2447225, 0, 0⟩,
  ⟨240, 3, 2447226, 2556373, 287559182001, 284810336265⟩,
  ⟨240, 3, 2556374, 2577791, 227887197390, 225211899366⟩,
  ⟨242, 3, 2577792, 2740085, 237159187125, 234447115245⟩,
  ⟨249, 3, 2740086, 3173302, 210647166675, 207879934011⟩,
  ⟨254, 3, 3173303, 3480227, 114359171775, 111647099895⟩]

private theorem hst_12_14 : statsWU 262 74 33 = (322728, 48074215, 15439536, 8573988199) := by decide +kernel
private theorem hpr_12_14 : checkProfile yB_lit yT_lit pB_12 pT_12 14 8 1 row_12_14 = true :=
  checkProfile_of_stats yStats_276 hst_12_14 (by decide +kernel)

private def row_12_15 : List AQInterval := [
  ⟨249, 4, 1890387, 2301091, 4086858490, 410692891⟩,
  ⟨254, 4, 2301092, 2424827, 0, 0⟩,
  ⟨240, 3, 2424828, 2548098, 287559182001, 284810336265⟩,
  ⟨240, 3, 2548099, 2566712, 227887197390, 225211899366⟩,
  ⟨242, 3, 2566713, 2734320, 237159187125, 234447115245⟩,
  ⟨242, 3, 2734321, 2746978, 177607202529, 174968678361⟩,
  ⟨244, 3, 2746979, 2894894, 186807192255, 184131894231⟩,
  ⟨253, 3, 2894895, 3408903, 169919161585, 167151932140⟩,
  ⟨258, 3, 3408904, 3480227, 13383182001, 10744657833⟩]

private theorem hst_12_15 : statsWU 261 74 33 = (321300, 47700079, 15369683, 8475964567) := by decide +kernel
private theorem hpr_12_15 : checkProfile yB_lit yT_lit pB_12 pT_12 15 8 1 row_12_15 = true :=
  checkProfile_of_stats yStats_276 hst_12_15 (by decide +kernel)

private def row_12_16 : List AQInterval := [
  ⟨252, 4, 2018168, 2377336, 0, 0⟩,
  ⟨255, 4, 2377337, 2438467, 0, 0⟩,
  ⟨240, 3, 2438468, 2539849, 287551182001, 284802339484⟩,
  ⟨240, 3, 2539850, 2554378, 227887197390, 225211899366⟩,
  ⟨242, 3, 2554379, 2728464, 237159187125, 234447115245⟩,
  ⟨242, 3, 2728465, 2739621, 177607202529, 174968678361⟩,
  ⟨244, 3, 2739622, 2889845, 186807192255, 184131894231⟩,
  ⟨255, 3, 2889846, 3480227, 179983151439, 177179212518⟩]

private theorem hst_12_16 : statsWU 260 74 33 = (319872, 47327371, 15299830, 8378687779) := by decide +kernel
private theorem hpr_12_16 : checkProfile yB_lit yT_lit pB_12 pT_12 16 8 1 row_12_16 = true :=
  checkProfile_of_stats yStats_276 hst_12_16 (by decide +kernel)

private def row_12_17 : List AQInterval := [
  ⟨256, 4, 2145949, 2445985, 0, 0⟩,
  ⟨240, 3, 2445986, 2529119, 287527182001, 284778349141⟩,
  ⟨240, 3, 2529120, 2542203, 227887197390, 225211899366⟩,
  ⟨242, 3, 2542204, 2721748, 237159187125, 234447115245⟩,
  ⟨242, 3, 2721749, 2732356, 177607202529, 174968678361⟩,
  ⟨244, 3, 2732357, 2884825, 186807192255, 184131894231⟩,
  ⟨244, 3, 2884826, 2888367, 127351207671, 124749457359⟩,
  ⟨246, 3, 2888368, 3034426, 136495197390, 133856673222⟩,
  ⟨252, 3, 3034427, 3357696, 164919166675, 162170333815⟩,
  ⟨257, 3, 3357697, 3480227, 68663171775, 65969486823⟩]

private theorem hst_12_17 : statsWU 259 74 33 = (318444, 46956091, 15229977, 8282154979) := by decide +kernel
private theorem hpr_12_17 : checkProfile yB_lit yT_lit pB_12 pT_12 17 8 1 row_12_17 = true :=
  checkProfile_of_stats yStats_276 hst_12_17 (by decide +kernel)

private def row_12_18 : List AQInterval := [
  ⟨259, 4, 2273730, 2449178, 0, 0⟩,
  ⟨240, 3, 2449179, 2518530, 287479182001, 284730368455⟩,
  ⟨240, 3, 2518531, 2524322, 227887197390, 225211899366⟩,
  ⟨242, 3, 2524323, 2715118, 237151187125, 234439118464⟩,
  ⟨252, 3, 2715119, 3285545, 225087151439, 222265063796⟩,
  ⟨256, 3, 3285546, 3480227, 63839176884, 61163878860⟩]

private theorem hst_12_18 : statsWU 258 74 33 = (317016, 46586239, 15160124, 8186363311) := by decide +kernel
private theorem hpr_12_18 : checkProfile yB_lit yT_lit pB_12 pT_12 18 8 1 row_12_18 = true :=
  checkProfile_of_stats yStats_276 hst_12_18 (by decide +kernel)

private def row_12_19 : List AQInterval := [
  ⟨262, 4, 2401511, 2468930, 0, 0⟩,
  ⟨240, 3, 2468931, 2508076, 287391182001, 284642403864⟩,
  ⟨242, 3, 2508077, 2660309, 296647171775, 293861751761⟩,
  ⟨242, 3, 2660310, 2708576, 237127187125, 234415128121⟩,
  ⟨242, 3, 2708577, 2715192, 177607202529, 174968678361⟩,
  ⟨244, 3, 2715193, 2873450, 186807192255, 184131894231⟩,
  ⟨255, 3, 2873451, 3475086, 179391151439, 176587450724⟩,
  ⟨260, 3, 3475087, 3480227, 22967171775, 20291873751⟩]

private theorem hst_12_19 : statsWU 257 74 33 = (315588, 46217815, 15090271, 8091309919) := by decide +kernel
private theorem hpr_12_19 : checkProfile yB_lit yT_lit pB_12 pT_12 19 8 1 row_12_19 = true :=
  checkProfile_of_stats yStats_276 hst_12_19 (by decide +kernel)

private def row_12_20 : List AQInterval := [
  ⟨242, 3, 2529292, 2702120, 237079187125, 234367147435⟩,
  ⟨242, 3, 2702121, 2706302, 177607202529, 174968678361⟩,
  ⟨244, 3, 2706303, 2867872, 186799192255, 184123897450⟩,
  ⟨256, 3, 2867873, 3409746, 243215131311, 240320957382⟩,
  ⟨258, 3, 3409747, 3480227, 13383182001, 10744657833⟩]

private theorem hst_12_20 : statsWU 256 74 33 = (314160, 45850819, 15020418, 7996991947) := by decide +kernel
private theorem hpr_12_20 : checkProfile yB_lit yT_lit pB_12 pT_12 20 8 1 row_12_20 = true :=
  checkProfile_of_stats yStats_276 hst_12_20 (by decide +kernel)

private def row_12_21 : List AQInterval := [
  ⟨256, 3, 2657073, 3253672, 299743116390, 296778166308⟩,
  ⟨256, 3, 3253673, 3480227, 63807176884, 61131891736⟩]

private theorem hst_12_21 : statsWU 255 74 33 = (312732, 45485251, 14950565, 7903406539) := by decide +kernel
private theorem hpr_12_21 : checkProfile yB_lit yT_lit pB_12 pT_12 21 8 1 row_12_21 = true :=
  checkProfile_of_stats yStats_276 hst_12_21 (by decide +kernel)

private def row_12_22 : List AQInterval := [
  ⟨259, 3, 2784854, 3453963, 254047116390, 251100553236⟩,
  ⟨259, 3, 3453964, 3480227, 18111176884, 15454278664⟩]

private theorem hst_12_22 : statsWU 254 74 33 = (311304, 45121111, 14880712, 7810550839) := by decide +kernel
private theorem hpr_12_22 : checkProfile yB_lit yT_lit pB_12 pT_12 22 8 1 row_12_22 = true :=
  checkProfile_of_stats yStats_276 hst_12_22 (by decide +kernel)

private def row_12_23 : List AQInterval := [
  ⟨262, 3, 2912635, 3480227, 208351116390, 205422940164⟩]

private theorem hst_12_23 : statsWU 253 74 33 = (309876, 44758399, 14810859, 7718421991) := by decide +kernel
private theorem hpr_12_23 : checkProfile yB_lit yT_lit pB_12 pT_12 23 8 1 row_12_23 = true :=
  checkProfile_of_stats yStats_276 hst_12_23 (by decide +kernel)

private def row_12_24 : List AQInterval := [
  ⟨255, 3, 3040416, 3458586, 176663151439, 173860548403⟩,
  ⟨259, 3, 3458587, 3480227, 17975176884, 15318333387⟩]

private theorem hst_12_24 : statsWU 252 74 33 = (308448, 44397115, 14741006, 7627017139) := by decide +kernel
private theorem hpr_12_24 : checkProfile yB_lit yT_lit pB_12 pT_12 24 8 1 row_12_24 = true :=
  checkProfile_of_stats yStats_276 hst_12_24 (by decide +kernel)

private def row_12_25 : List AQInterval := [
  ⟨257, 3, 3168197, 3480227, 126575156506, 123809018302⟩]

private theorem hst_12_25 : statsWU 251 74 33 = (307020, 44037259, 14671153, 7536333427) := by decide +kernel
private theorem hpr_12_25 : checkProfile yB_lit yT_lit pB_12 pT_12 25 8 1 row_12_25 = true :=
  checkProfile_of_stats yStats_276 hst_12_25 (by decide +kernel)

private def group12 : List (ℕ × List AQInterval) := [(7, row_12_7), (8, row_12_8), (9, row_12_9), (10, row_12_10), (11, row_12_11), (12, row_12_12), (13, row_12_13), (14, row_12_14), (15, row_12_15), (16, row_12_16), (17, row_12_17), (18, row_12_18), (19, row_12_19), (20, row_12_20), (21, row_12_21), (22, row_12_22), (23, row_12_23), (24, row_12_24), (25, row_12_25)]

theorem group12_ok : checkGroup 8 1 group12 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_12
  unfold group12
  refine checkGroup_go_cons rfl hpr_12_7 ?_
  refine checkGroup_go_cons rfl hpr_12_8 ?_
  refine checkGroup_go_cons rfl hpr_12_9 ?_
  refine checkGroup_go_cons rfl hpr_12_10 ?_
  refine checkGroup_go_cons rfl hpr_12_11 ?_
  refine checkGroup_go_cons rfl hpr_12_12 ?_
  refine checkGroup_go_cons rfl hpr_12_13 ?_
  refine checkGroup_go_cons rfl hpr_12_14 ?_
  refine checkGroup_go_cons rfl hpr_12_15 ?_
  refine checkGroup_go_cons rfl hpr_12_16 ?_
  refine checkGroup_go_cons rfl hpr_12_17 ?_
  refine checkGroup_go_cons rfl hpr_12_18 ?_
  refine checkGroup_go_cons rfl hpr_12_19 ?_
  refine checkGroup_go_cons rfl hpr_12_20 ?_
  refine checkGroup_go_cons rfl hpr_12_21 ?_
  refine checkGroup_go_cons rfl hpr_12_22 ?_
  refine checkGroup_go_cons rfl hpr_12_23 ?_
  refine checkGroup_go_cons rfl hpr_12_24 ?_
  refine checkGroup_go_cons rfl hpr_12_25 ?_
  exact checkGroup_go_nil

private def pB_13 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1418)) (.node (.leaf 2867) (.leaf 4356))) (.node (.node (.leaf 7250) (.leaf 10212)) (.node (.leaf 13243) (.leaf 17671)))) (.node (.node (.node (.leaf 22194) (.leaf 26819)) (.node (.leaf 32824) (.leaf 38954))) (.node (.node (.leaf 45211) (.leaf 52833)) (.node (.leaf 60603) (.leaf 68526))))) (.node (.node (.node (.node (.leaf 77793) (.leaf 87231)) (.node (.leaf 96843) (.leaf 107777))) (.node (.node (.leaf 118901) (.leaf 130218)) (.node (.leaf 142832) (.leaf 155652)))) (.node (.node (.node (.leaf 168681) (.leaf 182979)) (.node (.leaf 197496) (.leaf 212235))) (.node (.node (.leaf 228212) (.leaf 244418)) (.node (.leaf 260856) (.leaf 278498)))))) (.node (.node (.node (.node (.node (.leaf 296376) (.leaf 314493)) (.node (.leaf 333778) (.leaf 353304))) (.node (.node (.leaf 373076) (.leaf 393978)) (.node (.leaf 415127) (.leaf 436526)))) (.node (.node (.node (.leaf 459019) (.leaf 481761)) (.node (.leaf 504760) (.leaf 528812))) (.node (.node (.leaf 553119) (.leaf 577684)) (.node (.leaf 603266) (.leaf 629102))))) (.node (.node (.node (.node (.leaf 655203) (.leaf 682277)) (.node (.leaf 709611) (.leaf 737208))) (.node (.node (.leaf 765742) (.leaf 794532)) (.node (.leaf 823592) (.leaf 853543)))) (.node (.node (.node (.leaf 883756) (.leaf 914236)) (.node (.leaf 945571) (.leaf 977164))) (.node (.node (.leaf 1009031) (.leaf 1041707)) (.node (.leaf 1074647) (.leaf 1107858))))))) (.node (.node (.node (.node (.node (.node (.leaf 1141842) (.leaf 1176086)) (.node (.leaf 1210608) (.leaf 1245857))) (.node (.node (.leaf 1281372) (.leaf 1317162)) (.node (.leaf 1353643) (.leaf 1390386)))) (.node (.node (.node (.leaf 1427411) (.leaf 1465081)) (.node (.leaf 1503019) (.leaf 1541236))) (.node (.node (.leaf 1580062) (.leaf 1619152)) (.node (.leaf 1658528) (.leaf 1698467))))) (.node (.node (.node (.node (.leaf 1738676) (.leaf 1779168)) (.node (.leaf 1820187) (.leaf 1861472))) (.node (.node (.leaf 1903047) (.leaf 1945103)) (.node (.leaf 1987431) (.leaf 2030046)))) (.node (.node (.node (.leaf 2073106) (.leaf 2116434)) (.node (.leaf 2160056) (.leaf 2204077))) (.node (.node (.leaf 2248372) (.leaf 2292958)) (.node (.leaf 2337907) (.leaf 2383126)))))) (.node (.node (.node (.node (.node (.leaf 2428643) (.leaf 2474477)) (.node (.leaf 2520587) (.leaf 2566992))) (.node (.node (.leaf 2613678) (.leaf 2660637)) (.node (.leaf 2707855) (.leaf 2755352)))) (.node (.node (.node (.leaf 2803086) (.leaf 2851077)) (.node (.leaf 2899312) (.leaf 2947782))) (.node (.node (.leaf 2996474) (.leaf 3045409)) (.node (.leaf 3094544) (.leaf 3143900))))) (.node (.node (.node (.node (.leaf 3193465) (.leaf 3243229)) (.node (.leaf 3293180) (.leaf 3343340))) (.node (.node (.leaf 3393665) (.leaf 3444177)) (.node (.leaf 3494865) (.leaf 3545718)))) (.node (.node (.node (.leaf 3596726) (.leaf 3647879)) (.node (.leaf 3699167) (.leaf 3750581))) (.node (.node (.leaf 3802112) (.leaf 3853751)) (.node (.leaf 3905490) (.leaf 3957321)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4009236) (.leaf 4061228)) (.node (.leaf 4113290) (.leaf 4165415))) (.node (.node (.leaf 4217597) (.leaf 4269830)) (.node (.leaf 4322108) (.leaf 4374426)))) (.node (.node (.node (.leaf 4426779) (.leaf 4479162)) (.node (.leaf 4531571) (.leaf 4584002))) (.node (.node (.leaf 4636451) (.leaf 4688915)) (.node (.leaf 4741391) (.leaf 4793876))))) (.node (.node (.node (.node (.leaf 4846368) (.leaf 4898865)) (.node (.leaf 4951365) (.leaf 5003867))) (.node (.node (.leaf 5056370) (.leaf 5108873)) (.node (.leaf 5161376) (.leaf 5213879)))) (.node (.node (.node (.leaf 5266382) (.leaf 5318885)) (.node (.leaf 5371388) (.leaf 5423891))) (.node (.node (.leaf 5476394) (.leaf 5528897)) (.node (.leaf 5581400) (.leaf 5633903)))))) (.node (.node (.node (.node (.node (.leaf 5686406) (.leaf 5738909)) (.node (.leaf 5791412) (.leaf 5843915))) (.node (.node (.leaf 5896418) (.leaf 5948921)) (.node (.leaf 6001424) (.leaf 6053927)))) (.node (.node (.node (.leaf 6106430) (.leaf 6158933)) (.node (.leaf 6211436) (.leaf 6263939))) (.node (.node (.leaf 6316442) (.leaf 6368945)) (.node (.leaf 6421448) (.leaf 6473951))))) (.node (.node (.node (.node (.leaf 6526454) (.leaf 6578957)) (.node (.leaf 6631460) (.leaf 6683963))) (.node (.node (.leaf 6736466) (.leaf 6788969)) (.node (.leaf 6841472) (.leaf 6893975)))) (.node (.node (.node (.leaf 6946478) (.leaf 6998981)) (.node (.leaf 7051484) (.leaf 7103987))) (.node (.node (.leaf 7156490) (.leaf 7208993)) (.node (.leaf 7261496) (.leaf 7313999))))))) (.node (.node (.node (.node (.node (.node (.leaf 7366502) (.leaf 7419005)) (.node (.leaf 7471508) (.leaf 7524011))) (.node (.node (.leaf 7576514) (.leaf 7629017)) (.node (.leaf 7681520) (.leaf 7734023)))) (.node (.node (.node (.leaf 7786526) (.leaf 7839029)) (.node (.leaf 7891532) (.leaf 7944035))) (.node (.node (.leaf 7996538) (.leaf 8049041)) (.node (.leaf 8101544) (.leaf 8154047))))) (.node (.node (.node (.node (.leaf 8206550) (.leaf 8259053)) (.node (.leaf 8311556) (.leaf 8364059))) (.node (.node (.leaf 8416562) (.leaf 8469065)) (.node (.leaf 8521568) (.leaf 8574071)))) (.node (.node (.node (.leaf 8626574) (.leaf 8679077)) (.node (.leaf 8731580) (.leaf 8784083))) (.node (.node (.leaf 8836586) (.leaf 8889089)) (.node (.leaf 8941592) (.leaf 8994095)))))) (.node (.node (.node (.node (.node (.leaf 9046598) (.leaf 9099101)) (.node (.leaf 9151604) (.leaf 9204107))) (.node (.node (.leaf 9256610) (.leaf 9309113)) (.node (.leaf 9361616) (.leaf 9414119)))) (.node (.node (.node (.leaf 9466622) (.leaf 9519125)) (.node (.leaf 9571628) (.leaf 9624131))) (.node (.node (.leaf 9676634) (.leaf 9729137)) (.node (.leaf 9781640) (.leaf 9834143))))) (.node (.node (.node (.node (.leaf 9886646) (.leaf 9939149)) (.node (.leaf 9991652) (.leaf 10044155))) (.node (.node (.leaf 10096658) (.leaf 10149161)) (.node (.leaf 10201664) (.leaf 10254167)))) (.node (.node (.node (.leaf 10306670) (.leaf 10359173)) (.node (.leaf 10411676) (.leaf 10464179))) (.node (.node (.leaf 10516682) (.leaf 10569185)) (.node (.leaf 10621688) (.leaf 10674191))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10726694) (.leaf 10779197)) (.node (.leaf 10831700) (.leaf 10884203))) (.node (.node (.leaf 10936706) (.leaf 10989209)) (.node (.leaf 11041712) (.leaf 11094215)))) (.node (.node (.node (.leaf 11146718) (.leaf 11199221)) (.node (.leaf 11251724) (.leaf 11304227))) (.node (.node (.leaf 11356730) (.leaf 11409233)) (.node (.leaf 11461736) (.leaf 11514239))))) (.node (.node (.node (.node (.leaf 11566742) (.leaf 11619245)) (.node (.leaf 11671748) (.leaf 11724251))) (.node (.node (.leaf 11776754) (.leaf 11829257)) (.node (.leaf 11881760) (.leaf 11934263)))) (.node (.node (.node (.leaf 11986766) (.leaf 12039269)) (.node (.leaf 12091772) (.leaf 12144275))) (.node (.node (.leaf 12196778) (.leaf 12249281)) (.node (.leaf 12301784) (.leaf 12354287)))))) (.node (.node (.node (.node (.node (.leaf 12406790) (.leaf 12459293)) (.node (.leaf 12511796) (.leaf 12564299))) (.node (.node (.leaf 12616802) (.leaf 12669305)) (.node (.leaf 12721808) (.leaf 12774311)))) (.node (.node (.node (.leaf 12826814) (.leaf 12879317)) (.node (.leaf 12931820) (.leaf 12984323))) (.node (.node (.leaf 13036826) (.leaf 13089329)) (.node (.leaf 13141832) (.leaf 13194335))))) (.node (.node (.node (.node (.leaf 13246838) (.leaf 13299341)) (.node (.leaf 13351844) (.leaf 13404347))) (.node (.node (.leaf 13456850) (.leaf 13509353)) (.node (.leaf 13561856) (.leaf 13614359)))) (.node (.node (.node (.leaf 13666862) (.leaf 13719365)) (.node (.leaf 13771868) (.leaf 13824371))) (.node (.node (.leaf 13876874) (.leaf 13929377)) (.node (.leaf 13981880) (.leaf 14034383))))))) (.node (.node (.node (.node (.node (.node (.leaf 14086886) (.leaf 14139389)) (.node (.leaf 14191892) (.leaf 14244395))) (.node (.node (.leaf 14296898) (.leaf 14349401)) (.node (.leaf 14401904) (.leaf 14454407)))) (.node (.node (.node (.leaf 14506910) (.leaf 14559413)) (.node (.leaf 14611916) (.leaf 14664419))) (.node (.node (.leaf 14716922) (.leaf 14769425)) (.node (.leaf 14821928) (.leaf 14874431))))) (.node (.node (.node (.node (.leaf 14926934) (.leaf 14979437)) (.node (.leaf 15031940) (.leaf 15084443))) (.node (.node (.leaf 15136946) (.leaf 15189449)) (.node (.leaf 15241952) (.leaf 15294455)))) (.node (.node (.node (.leaf 15346958) (.leaf 15399461)) (.node (.leaf 15451964) (.leaf 15504467))) (.node (.node (.leaf 15556970) (.leaf 15609473)) (.node (.leaf 15661976) (.leaf 15714479)))))) (.node (.node (.node (.node (.node (.leaf 15766982) (.leaf 15819485)) (.node (.leaf 15871988) (.leaf 15924491))) (.node (.node (.leaf 15976994) (.leaf 16029497)) (.node (.leaf 16082000) (.leaf 16134503)))) (.node (.node (.node (.leaf 16187006) (.leaf 16239509)) (.node (.leaf 16292012) (.leaf 16344515))) (.node (.node (.leaf 16397018) (.leaf 16449521)) (.node (.leaf 16502024) (.leaf 16554527))))) (.node (.node (.node (.node (.leaf 16607030) (.leaf 16659533)) (.node (.leaf 16712036) (.leaf 16764539))) (.node (.node (.leaf 16817042) (.leaf 16869545)) (.node (.leaf 16922048) (.leaf 16974551)))) (.node (.node (.node (.leaf 17027054) (.leaf 17079557)) (.node (.leaf 17132060) (.leaf 17184563))) (.node (.node (.leaf 17237066) (.leaf 17289569)) (.node (.leaf 17342072) (.leaf 17394575)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17447078) (.leaf 17499581)) (.node (.leaf 17552084) (.leaf 17604587))) (.node (.node (.leaf 17657090) (.leaf 17709593)) (.node (.leaf 17762096) (.leaf 17814599)))) (.node (.node (.node (.leaf 17867102) (.leaf 17919605)) (.node (.leaf 17972108) (.leaf 18024611))) (.node (.node (.leaf 18077114) (.leaf 18129617)) (.node (.leaf 18182120) (.leaf 18234623))))) (.node (.node (.node (.node (.leaf 18287126) (.leaf 18339629)) (.node (.leaf 18392132) (.leaf 18444635))) (.node (.node (.leaf 18497138) (.leaf 18549641)) (.node (.leaf 18602144) (.leaf 18654647)))) (.node (.node (.node (.leaf 18707150) (.leaf 18759653)) (.node (.leaf 18812156) (.leaf 18864659))) (.node (.node (.leaf 18917162) (.leaf 18969665)) (.node (.leaf 19022168) (.leaf 19074671)))))) (.node (.node (.node (.node (.node (.leaf 19127174) (.leaf 19179677)) (.node (.leaf 19232180) (.leaf 19284683))) (.node (.node (.leaf 19337186) (.leaf 19389689)) (.node (.leaf 19442192) (.leaf 19494695)))) (.node (.node (.node (.leaf 19547198) (.leaf 19599701)) (.node (.leaf 19652204) (.leaf 19704707))) (.node (.node (.leaf 19757210) (.leaf 19809713)) (.node (.leaf 19862216) (.leaf 19914719))))) (.node (.node (.node (.node (.leaf 19967222) (.leaf 20019725)) (.node (.leaf 20072228) (.leaf 20124731))) (.node (.node (.leaf 20177234) (.leaf 20229737)) (.node (.leaf 20282240) (.leaf 20334743)))) (.node (.node (.node (.leaf 20387246) (.leaf 20439749)) (.node (.leaf 20492252) (.leaf 20544755))) (.node (.node (.leaf 20597258) (.leaf 20649761)) (.node (.leaf 20702264) (.leaf 20754767))))))) (.node (.node (.node (.node (.node (.node (.leaf 20807270) (.leaf 20859773)) (.node (.leaf 20912276) (.leaf 20964779))) (.node (.node (.leaf 21017282) (.leaf 21069785)) (.node (.leaf 21122288) (.leaf 21174791)))) (.node (.node (.node (.leaf 21227294) (.leaf 21279797)) (.node (.leaf 21332300) (.leaf 21384803))) (.node (.node (.leaf 21437306) (.leaf 21489809)) (.node (.leaf 21542312) (.leaf 21594815))))) (.node (.node (.node (.node (.leaf 21647318) (.leaf 21699821)) (.node (.leaf 21752324) (.leaf 21804827))) (.node (.node (.leaf 21857330) (.leaf 21909833)) (.node (.leaf 21962336) (.leaf 22014839)))) (.node (.node (.node (.leaf 22067342) (.leaf 22119845)) (.node (.leaf 22172348) (.leaf 22224851))) (.node (.node (.leaf 22277354) (.leaf 22329857)) (.node (.leaf 22382360) (.leaf 22434863)))))) (.node (.node (.node (.node (.node (.leaf 22487366) (.leaf 22539869)) (.node (.leaf 22592372) (.leaf 22644875))) (.node (.node (.leaf 22697378) (.leaf 22749881)) (.node (.leaf 22802384) (.leaf 22854887)))) (.node (.node (.node (.leaf 22907390) (.leaf 22959893)) (.node (.leaf 23012396) (.leaf 23064899))) (.node (.node (.leaf 23117402) (.leaf 23169905)) (.node (.leaf 23222408) (.leaf 23274911))))) (.node (.node (.node (.node (.leaf 23327414) (.leaf 23379917)) (.node (.leaf 23432420) (.leaf 23484923))) (.node (.node (.leaf 23537426) (.leaf 23589929)) (.node (.leaf 23642432) (.leaf 23694935)))) (.node (.node (.node (.leaf 23747438) (.leaf 23799941)) (.node (.leaf 23852444) (.leaf 23904947))) (.node (.node (.leaf 23957450) (.leaf 24009953)) (.node (.leaf 24062456) (.leaf 24114959))))))))))
private def pT_13 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27336))) (.node (.node (.leaf 30373) (.leaf 33654)) (.node (.leaf 37189) (.leaf 40991)))) (.node (.node (.node (.leaf 45070) (.leaf 49440)) (.node (.leaf 54110) (.leaf 59095))) (.node (.node (.leaf 64404) (.leaf 70052)) (.node (.leaf 76048) (.leaf 82408))))) (.node (.node (.node (.node (.leaf 89140) (.leaf 96261)) (.node (.leaf 103779) (.leaf 111711))) (.node (.node (.leaf 120065) (.leaf 128859)) (.node (.leaf 138100) (.leaf 147806)))) (.node (.node (.node (.leaf 157985) (.leaf 168654)) (.node (.leaf 179821) (.leaf 191504))) (.node (.node (.leaf 203710) (.leaf 216457)) (.node (.leaf 229753) (.leaf 243615))))))) (.node (.node (.node (.node (.node (.node (.leaf 258051) (.leaf 273079)) (.node (.leaf 288706) (.leaf 304950))) (.node (.node (.leaf 321819) (.leaf 339330)) (.node (.leaf 357491) (.leaf 376320)))) (.node (.node (.node (.leaf 395824) (.leaf 416021)) (.node (.leaf 436919) (.leaf 458535))) (.node (.node (.leaf 480877) (.leaf 503963)) (.node (.leaf 527800) (.leaf 552406))))) (.node (.node (.node (.node (.leaf 577789) (.leaf 603966)) (.node (.leaf 630945) (.leaf 658744))) (.node (.node (.leaf 687370) (.leaf 716841)) (.node (.leaf 747165) (.leaf 778359)))) (.node (.node (.node (.leaf 810431) (.leaf 843399)) (.node (.leaf 877270) (.leaf 912062))) (.node (.node (.leaf 947783) (.leaf 984450)) (.node (.leaf 1022071) (.leaf 1060664)))))) (.node (.node (.node (.node (.node (.leaf 1100236) (.leaf 1140805)) (.node (.leaf 1182379) (.leaf 1224975))) (.node (.node (.leaf 1268601) (.leaf 1313274)) (.node (.leaf 1359002) (.leaf 1405801)))) (.node (.node (.node (.leaf 1453680) (.leaf 1502654)) (.node (.leaf 1552732) (.leaf 1603929))) (.node (.node (.leaf 1656254) (.leaf 1709721)) (.node (.leaf 1764340) (.leaf 1820124))))) (.node (.node (.node (.node (.leaf 1877083) (.leaf 1935230)) (.node (.leaf 1994575) (.leaf 2055130))) (.node (.node (.leaf 2116906) (.leaf 2179914)) (.node (.leaf 2244165) (.leaf 2309670)))) (.node (.node (.node (.leaf 2376439) (.leaf 2444482)) (.node (.leaf 2513809) (.leaf 2584429))) (.node (.node (.leaf 2656351) (.leaf 2729584)) (.node (.leaf 2804136) (.leaf 2880015)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2957229) (.leaf 3035785)) (.node (.leaf 3115690) (.leaf 3196951))) (.node (.node (.leaf 3279574) (.leaf 3363565)) (.node (.leaf 3448930) (.leaf 3535674)))) (.node (.node (.node (.leaf 3623802) (.leaf 3713319)) (.node (.leaf 3804229) (.leaf 3896536))) (.node (.node (.leaf 3990244) (.leaf 4085356)) (.node (.leaf 4181875) (.leaf 4279804))))) (.node (.node (.node (.node (.leaf 4379145) (.leaf 4479900)) (.node (.leaf 4582071) (.leaf 4685659))) (.node (.node (.leaf 4790665) (.leaf 4897090)) (.node (.leaf 5004934) (.leaf 5114197)))) (.node (.node (.node (.leaf 5224879) (.leaf 5336980)) (.node (.leaf 5450500) (.leaf 5565439))) (.node (.node (.leaf 5681797) (.leaf 5799574)) (.node (.leaf 5918770) (.leaf 6039385)))))) (.node (.node (.node (.node (.node (.leaf 6161419) (.leaf 6284872)) (.node (.leaf 6409744) (.leaf 6536035))) (.node (.node (.leaf 6663745) (.leaf 6792874)) (.node (.leaf 6923422) (.leaf 7055389)))) (.node (.node (.node (.leaf 7188775) (.leaf 7323580)) (.node (.leaf 7459804) (.leaf 7597447))) (.node (.node (.leaf 7736509) (.leaf 7876990)) (.node (.leaf 8018890) (.leaf 8162209))))) (.node (.node (.node (.node (.leaf 8306947) (.leaf 8453104)) (.node (.leaf 8600680) (.leaf 8749675))) (.node (.node (.leaf 8900089) (.leaf 9051922)) (.node (.leaf 9205174) (.leaf 9359845)))) (.node (.node (.node (.leaf 9515935) (.leaf 9673444)) (.node (.leaf 9832372) (.leaf 9992719))) (.node (.node (.leaf 10154485) (.leaf 10317670)) (.node (.leaf 10482274) (.leaf 10648297))))))) (.node (.node (.node (.node (.node (.node (.leaf 10815739) (.leaf 10984600)) (.node (.leaf 11154880) (.leaf 11326579))) (.node (.node (.leaf 11499697) (.leaf 11674234)) (.node (.leaf 11850190) (.leaf 12027565)))) (.node (.node (.node (.leaf 12206359) (.leaf 12386572)) (.node (.leaf 12568204) (.leaf 12751255))) (.node (.node (.leaf 12935725) (.leaf 13121614)) (.node (.leaf 13308922) (.leaf 13497649))))) (.node (.node (.node (.node (.leaf 13687795) (.leaf 13879360)) (.node (.leaf 14072344) (.leaf 14266747))) (.node (.node (.leaf 14462569) (.leaf 14659810)) (.node (.leaf 14858470) (.leaf 15058549)))) (.node (.node (.node (.leaf 15260047) (.leaf 15462964)) (.node (.leaf 15667300) (.leaf 15873055))) (.node (.node (.leaf 16080229) (.leaf 16288822)) (.node (.leaf 16498834) (.leaf 16710265)))))) (.node (.node (.node (.node (.node (.leaf 16923115) (.leaf 17137384)) (.node (.leaf 17353072) (.leaf 17570179))) (.node (.node (.leaf 17788705) (.leaf 18008650)) (.node (.leaf 18230014) (.leaf 18452797)))) (.node (.node (.node (.leaf 18676999) (.leaf 18902620)) (.node (.leaf 19129660) (.leaf 19358119))) (.node (.node (.leaf 19587997) (.leaf 19819294)) (.node (.leaf 20052010) (.leaf 20286145))))) (.node (.node (.node (.node (.leaf 20521699) (.leaf 20758672)) (.node (.leaf 20997064) (.leaf 21236875))) (.node (.node (.leaf 21478105) (.leaf 21720754)) (.node (.leaf 21964822) (.leaf 22210309)))) (.node (.node (.node (.leaf 22457215) (.leaf 22705540)) (.node (.leaf 22955284) (.leaf 23206447))) (.node (.node (.leaf 23459029) (.leaf 23713030)) (.node (.leaf 23968450) (.leaf 24225289))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24483547) (.leaf 24743224)) (.node (.leaf 25004320) (.leaf 25266835))) (.node (.node (.leaf 25530769) (.leaf 25796122)) (.node (.leaf 26062894) (.leaf 26331085)))) (.node (.node (.node (.leaf 26600695) (.leaf 26871724)) (.node (.leaf 27144172) (.leaf 27418039))) (.node (.node (.leaf 27693325) (.leaf 27970030)) (.node (.leaf 28248154) (.leaf 28527697))))) (.node (.node (.node (.node (.leaf 28808659) (.leaf 29091040)) (.node (.leaf 29374840) (.leaf 29660059))) (.node (.node (.leaf 29946697) (.leaf 30234754)) (.node (.leaf 30524230) (.leaf 30815125)))) (.node (.node (.node (.leaf 31107439) (.leaf 31401172)) (.node (.leaf 31696324) (.leaf 31992895))) (.node (.node (.leaf 32290885) (.leaf 32590294)) (.node (.leaf 32891122) (.leaf 33193369)))))) (.node (.node (.node (.node (.node (.leaf 33497035) (.leaf 33802120)) (.node (.leaf 34108624) (.leaf 34416547))) (.node (.node (.leaf 34725889) (.leaf 35036650)) (.node (.leaf 35348830) (.leaf 35662429)))) (.node (.node (.node (.leaf 35977447) (.leaf 36293884)) (.node (.leaf 36611740) (.leaf 36931015))) (.node (.node (.leaf 37251709) (.leaf 37573822)) (.node (.leaf 37897354) (.leaf 38222305))))) (.node (.node (.node (.node (.leaf 38548675) (.leaf 38876464)) (.node (.leaf 39205672) (.leaf 39536299))) (.node (.node (.leaf 39868345) (.leaf 40201810)) (.node (.leaf 40536694) (.leaf 40872997)))) (.node (.node (.node (.leaf 41210719) (.leaf 41549860)) (.node (.leaf 41890420) (.leaf 42232399))) (.node (.node (.leaf 42575797) (.leaf 42920614)) (.node (.leaf 43266850) (.leaf 43614505))))))) (.node (.node (.node (.node (.node (.node (.leaf 43963579) (.leaf 44314072)) (.node (.leaf 44665984) (.leaf 45019315))) (.node (.node (.leaf 45374065) (.leaf 45730234)) (.node (.leaf 46087822) (.leaf 46446829)))) (.node (.node (.node (.leaf 46807255) (.leaf 47169100)) (.node (.leaf 47532364) (.leaf 47897047))) (.node (.node (.leaf 48263149) (.leaf 48630670)) (.node (.leaf 48999610) (.leaf 49369969))))) (.node (.node (.node (.node (.leaf 49741747) (.leaf 50114944)) (.node (.leaf 50489560) (.leaf 50865595))) (.node (.node (.leaf 51243049) (.leaf 51621922)) (.node (.leaf 52002214) (.leaf 52383925)))) (.node (.node (.node (.leaf 52767055) (.leaf 53151604)) (.node (.leaf 53537572) (.leaf 53924959))) (.node (.node (.leaf 54313765) (.leaf 54703990)) (.node (.leaf 55095634) (.leaf 55488697)))))) (.node (.node (.node (.node (.node (.leaf 55883179) (.leaf 56279080)) (.node (.leaf 56676400) (.leaf 57075139))) (.node (.node (.leaf 57475297) (.leaf 57876874)) (.node (.leaf 58279870) (.leaf 58684285)))) (.node (.node (.node (.leaf 59090119) (.leaf 59497372)) (.node (.leaf 59906044) (.leaf 60316135))) (.node (.node (.leaf 60727645) (.leaf 61140574)) (.node (.leaf 61554922) (.leaf 61970689))))) (.node (.node (.node (.node (.leaf 62387875) (.leaf 62806480)) (.node (.leaf 63226504) (.leaf 63647947))) (.node (.node (.leaf 64070809) (.leaf 64495090)) (.node (.leaf 64920790) (.leaf 65347909)))) (.node (.node (.node (.leaf 65776447) (.leaf 66206404)) (.node (.leaf 66637780) (.leaf 67070575))) (.node (.node (.leaf 67504789) (.leaf 67940422)) (.node (.leaf 68377474) (.leaf 68815945)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 69255835) (.leaf 69697144)) (.node (.leaf 70139872) (.leaf 70584019))) (.node (.node (.leaf 71029585) (.leaf 71476570)) (.node (.leaf 71924974) (.leaf 72374797)))) (.node (.node (.node (.leaf 72826039) (.leaf 73278700)) (.node (.leaf 73732780) (.leaf 74188279))) (.node (.node (.leaf 74645197) (.leaf 75103534)) (.node (.leaf 75563290) (.leaf 76024465))))) (.node (.node (.node (.node (.leaf 76487059) (.leaf 76951072)) (.node (.leaf 77416504) (.leaf 77883355))) (.node (.node (.leaf 78351625) (.leaf 78821314)) (.node (.leaf 79292422) (.leaf 79764949)))) (.node (.node (.node (.leaf 80238895) (.leaf 80714260)) (.node (.leaf 81191044) (.leaf 81669247))) (.node (.node (.leaf 82148869) (.leaf 82629910)) (.node (.leaf 83112370) (.leaf 83596249)))))) (.node (.node (.node (.node (.node (.leaf 84081547) (.leaf 84568264)) (.node (.leaf 85056400) (.leaf 85545955))) (.node (.node (.leaf 86036929) (.leaf 86529322)) (.node (.leaf 87023134) (.leaf 87518365)))) (.node (.node (.node (.leaf 88015015) (.leaf 88513084)) (.node (.leaf 89012572) (.leaf 89513479))) (.node (.node (.leaf 90015805) (.leaf 90519550)) (.node (.leaf 91024714) (.leaf 91531297))))) (.node (.node (.node (.node (.leaf 92039299) (.leaf 92548720)) (.node (.leaf 93059560) (.leaf 93571819))) (.node (.node (.leaf 94085497) (.leaf 94600594)) (.node (.leaf 95117110) (.leaf 95635045)))) (.node (.node (.node (.leaf 96154399) (.leaf 96675172)) (.node (.leaf 97197364) (.leaf 97720975))) (.node (.node (.leaf 98246005) (.leaf 98772454)) (.node (.leaf 99300322) (.leaf 99829609))))))) (.node (.node (.node (.node (.node (.node (.leaf 100360315) (.leaf 100892440)) (.node (.leaf 101425984) (.leaf 101960947))) (.node (.node (.leaf 102497329) (.leaf 103035130)) (.node (.leaf 103574350) (.leaf 104114989)))) (.node (.node (.node (.leaf 104657047) (.leaf 105200524)) (.node (.leaf 105745420) (.leaf 106291735))) (.node (.node (.leaf 106839469) (.leaf 107388622)) (.node (.leaf 107939194) (.leaf 108491185))))) (.node (.node (.node (.node (.leaf 109044595) (.leaf 109599424)) (.node (.leaf 110155672) (.leaf 110713339))) (.node (.node (.leaf 111272425) (.leaf 111832930)) (.node (.leaf 112394854) (.leaf 112958197)))) (.node (.node (.node (.leaf 113522959) (.leaf 114089140)) (.node (.leaf 114656740) (.leaf 115225759))) (.node (.node (.leaf 115796197) (.leaf 116368054)) (.node (.leaf 116941330) (.leaf 117516025)))))) (.node (.node (.node (.node (.node (.leaf 118092139) (.leaf 118669672)) (.node (.leaf 119248624) (.leaf 119828995))) (.node (.node (.leaf 120410785) (.leaf 120993994)) (.node (.leaf 121578622) (.leaf 122164669)))) (.node (.node (.node (.leaf 122752135) (.leaf 123341020)) (.node (.leaf 123931324) (.leaf 124523047))) (.node (.node (.leaf 125116189) (.leaf 125710750)) (.node (.leaf 126306730) (.leaf 126904129))))) (.node (.node (.node (.node (.leaf 127502947) (.leaf 128103184)) (.node (.leaf 128704840) (.leaf 129307915))) (.node (.node (.leaf 129912409) (.leaf 130518322)) (.node (.leaf 131125654) (.leaf 131734405)))) (.node (.node (.node (.leaf 132344575) (.leaf 132956164)) (.node (.leaf 133569172) (.leaf 134183599))) (.node (.node (.leaf 134799445) (.leaf 135416710)) (.node (.leaf 136035394) (.leaf 136655497))))))))))

private theorem hpT_13 : buildWUTables (W_BIG - 8) (U_BIG - 2) = (pB_13, pT_13) := by decide +kernel

private def row_13_6 : List AQInterval := [
  ⟨229, 5, 740358, 1043845, 0, 0⟩,
  ⟨229, 4, 1043846, 1445414, 232510858490, 228742780784⟩,
  ⟨234, 4, 1445415, 1744332, 45198905925, 41658891150⟩,
  ⟨241, 4, 1744333, 2019775, 0, 0⟩,
  ⟨247, 4, 2019776, 2206124, 0, 0⟩,
  ⟨233, 3, 2206125, 2216765, 272503202529, 269826494583⟩,
  ⟨234, 3, 2216766, 2310321, 276799197390, 274104218400⟩,
  ⟨236, 3, 2310322, 2458433, 285495187125, 282763666047⟩,
  ⟨242, 3, 2458434, 2853984, 253511171775, 250743108609⟩,
  ⟨226, 1, 2853985, 3480227, 0, 0⟩]

private theorem hst_13_6 : statsWU 270 74 32 = (332046, 50795470, 15851000, 9326176948) := by decide +kernel
private theorem hpr_13_6 : checkProfile yB_lit yT_lit pB_13 pT_13 6 8 2 row_13_6 = true :=
  checkProfile_of_stats yStats_276 hst_13_6 (by decide +kernel)

private def row_13_7 : List AQInterval := [
  ⟨233, 5, 868139, 1069941, 0, 0⟩,
  ⟨239, 4, 1069942, 1671834, 259774792482, 255783264672⟩,
  ⟨239, 4, 1671835, 1946234, 0, 0⟩,
  ⟨245, 4, 1946235, 2146620, 0, 0⟩,
  ⟨250, 4, 2146621, 2277244, 0, 0⟩,
  ⟨240, 3, 2277245, 2651592, 303527166675, 300722561421⟩,
  ⟨246, 3, 2651593, 3071246, 212711166675, 209943103509⟩,
  ⟨203, 0, 3071247, 3480227, 0, 0⟩]

private theorem hst_13_7 : statsWU 269 74 32 = (330627, 50412340, 15781777, 9222731848) := by decide +kernel
private theorem hpr_13_7 : checkProfile yB_lit yT_lit pB_13 pT_13 7 8 2 row_13_7 = true :=
  checkProfile_of_stats yStats_276 hst_13_7 (by decide +kernel)

private def row_13_8 : List AQInterval := [
  ⟨232, 4, 995920, 1533268, 239150838424, 235315496494⟩,
  ⟨236, 4, 1533269, 1813777, 49726892302, 46141203136⟩,
  ⟨243, 4, 1813778, 2081760, 0, 0⟩,
  ⟨249, 4, 2081761, 2251430, 0, 0⟩,
  ⟨240, 3, 2251431, 2617373, 303527166675, 300722561421⟩,
  ⟨245, 3, 2617374, 2992351, 208103171775, 205353379653⟩,
  ⟨234, 2, 2992352, 3480227, 0, 0⟩]

private theorem hst_13_8 : statsWU 268 74 32 = (329208, 50030629, 15712554, 9120051589) := by decide +kernel
private theorem hpr_13_8 : checkProfile yB_lit yT_lit pB_13 pT_13 8 8 2 row_13_8 = true :=
  checkProfile_of_stats yStats_276 hst_13_8 (by decide +kernel)

private def row_13_9 : List AQInterval := [
  ⟨245, 4, 1123701, 1739556, 206078779630, 202067487160⟩,
  ⟨241, 4, 1739557, 2012056, 0, 0⟩,
  ⟨247, 4, 2012057, 2197487, 0, 0⟩,
  ⟨251, 4, 2197488, 2291518, 0, 0⟩,
  ⟨242, 3, 2291519, 2693888, 312991156506, 310150009164⟩,
  ⟨247, 3, 2693889, 3120565, 158159176884, 155445926850⟩,
  ⟨202, 0, 3120566, 3480227, 0, 0⟩]

private theorem hst_13_9 : statsWU 267 74 32 = (327789, 49650337, 15643331, 9018133333) := by decide +kernel
private theorem hpr_13_9 : checkProfile yB_lit yT_lit pB_13 pT_13 9 8 2 row_13_9 = true :=
  checkProfile_of_stats yStats_276 hst_13_9 (by decide +kernel)

private def row_13_10 : List AQInterval := [
  ⟨235, 4, 1251482, 1682726, 178966845091, 175177180771⟩,
  ⟨240, 4, 1682727, 1974480, 0, 0⟩,
  ⟨246, 4, 1974481, 2167555, 0, 0⟩,
  ⟨251, 4, 2167556, 2287771, 0, 0⟩,
  ⟨238, 3, 2287772, 2470576, 294383176884, 291615113718⟩,
  ⟨245, 3, 2470577, 2896600, 267583156506, 264760280208⟩,
  ⟨250, 3, 2896601, 3300242, 112751176884, 110056197894⟩,
  ⟨202, 0, 3300243, 3480227, 0, 0⟩]

private theorem hst_13_10 : statsWU 266 74 32 = (326370, 49271464, 15574108, 8916974242) := by decide +kernel
private theorem hpr_13_10 : checkProfile yB_lit yT_lit pB_13 pT_13 10 8 2 row_13_10 = true :=
  checkProfile_of_stats yStats_276 hst_13_10 (by decide +kernel)

private def row_13_11 : List AQInterval := [
  ⟨238, 4, 1379263, 1828151, 119846851780, 116102507761⟩,
  ⟨243, 4, 1828152, 2073894, 0, 0⟩,
  ⟨248, 4, 2073895, 2217803, 0, 0⟩,
  ⟨252, 4, 2217804, 2301344, 0, 0⟩,
  ⟨241, 3, 2301345, 2631305, 308207161585, 305384288506⟩,
  ⟨250, 3, 2631306, 3171765, 231991146385, 229150011919⟩,
  ⟨254, 3, 3171766, 3480227, 71879171775, 69184192785⟩]

private theorem hst_13_11 : statsWU 265 74 32 = (324951, 48894010, 15504885, 8816571478) := by decide +kernel
private theorem hpr_13_11 : checkProfile yB_lit yT_lit pB_13 pT_13 11 8 2 row_13_11 = true :=
  checkProfile_of_stats yStats_276 hst_13_11 (by decide +kernel)

private def row_13_12 : List AQInterval := [
  ⟨241, 4, 1507044, 1967666, 60750858490, 57051892714⟩,
  ⟨246, 4, 1967667, 2161956, 0, 0⟩,
  ⟨251, 4, 2161957, 2280117, 0, 0⟩,
  ⟨238, 3, 2280118, 2458206, 294383176884, 291615113718⟩,
  ⟨245, 3, 2458207, 2887763, 267551156506, 264728293084⟩,
  ⟨250, 3, 2887764, 3293118, 112751176884, 110056197894⟩,
  ⟨236, 2, 3293119, 3480227, 555055456374, 553082183622⟩]

private theorem hst_13_12 : statsWU 264 74 32 = (323532, 48517975, 15435662, 8716922203) := by decide +kernel
private theorem hpr_13_12 : checkProfile yB_lit yT_lit pB_13 pT_13 12 8 2 row_13_12 = true :=
  checkProfile_of_stats yStats_276 hst_13_12 (by decide +kernel)

private def row_13_13 : List AQInterval := [
  ⟨244, 4, 1634825, 2100500, 1670865219, 0⟩,
  ⟨249, 4, 2100501, 2235225, 0, 0⟩,
  ⟨252, 4, 2235226, 2292067, 0, 0⟩,
  ⟨241, 3, 2292068, 2621408, 308135161585, 305312317477⟩,
  ⟨249, 3, 2621409, 3126042, 226967151439, 224144307331⟩,
  ⟨254, 3, 3126043, 3480227, 71879171775, 69184192785⟩]

private theorem hst_13_13 : statsWU 263 74 32 = (322113, 48143359, 15366439, 8618023579) := by decide +kernel
private theorem hpr_13_13 : checkProfile yB_lit yT_lit pB_13 pT_13 13 8 2 row_13_13 = true :=
  checkProfile_of_stats yStats_276 hst_13_13 (by decide +kernel)

private def row_13_14 : List AQInterval := [
  ⟨246, 4, 1762606, 2155156, 5438851780, 1740542680⟩,
  ⟨250, 4, 2155157, 2253303, 0, 0⟩,
  ⟨238, 3, 2253304, 2444975, 294375176884, 291607116937⟩,
  ⟨238, 3, 2444976, 2481929, 235719192255, 233024213265⟩,
  ⟨240, 3, 2481930, 2620147, 244503182001, 241771660923⟩,
  ⟨250, 3, 2620148, 3160490, 231719146385, 228878121365⟩,
  ⟨254, 3, 3160491, 3480227, 71879171775, 69184192785⟩]

private theorem hst_13_14 : statsWU 262 74 32 = (320694, 47770162, 15297216, 8519872768) := by decide +kernel
private theorem hpr_13_14 : checkProfile yB_lit yT_lit pB_13 pT_13 14 8 2 row_13_14 = true :=
  checkProfile_of_stats yStats_276 hst_13_14 (by decide +kernel)

private def row_13_15 : List AQInterval := [
  ⟨250, 4, 1890387, 2249294, 0, 0⟩,
  ⟨238, 3, 2249295, 2437817, 294351176884, 291583126594⟩,
  ⟨245, 3, 2437818, 2875124, 267279156506, 264456402530⟩,
  ⟨249, 3, 2875125, 3232068, 108279182001, 105602474055⟩,
  ⟨255, 3, 3232069, 3480227, 17463182001, 14823016143⟩]

private theorem hst_13_15 : statsWU 261 74 32 = (319275, 47398384, 15227993, 8422466932) := by decide +kernel
private theorem hpr_13_15 : checkProfile yB_lit yT_lit pB_13 pT_13 15 8 2 row_13_15 = true :=
  checkProfile_of_stats yStats_276 hst_13_15 (by decide +kernel)

private def row_13_16 : List AQInterval := [
  ⟨253, 4, 2018168, 2284414, 0, 0⟩,
  ⟨238, 3, 2284415, 2430762, 294303176884, 291535145908⟩,
  ⟨238, 3, 2430763, 2466471, 235719192255, 233024213265⟩,
  ⟨248, 3, 2466472, 2989048, 280983141345, 278106069963⟩,
  ⟨251, 3, 2989049, 3326070, 117287171775, 114573921741⟩,
  ⟨257, 3, 3326071, 3480227, 26471171775, 23794463829⟩]

private theorem hst_13_16 : statsWU 260 74 32 = (317856, 47028025, 15158770, 8325803233) := by decide +kernel
private theorem hpr_13_16 : checkProfile yB_lit yT_lit pB_13 pT_13 16 8 2 row_13_16 = true :=
  checkProfile_of_stats yStats_276 hst_13_16 (by decide +kernel)

private def row_13_17 : List AQInterval := [
  ⟨256, 4, 2145949, 2287996, 0, 0⟩,
  ⟨238, 3, 2287997, 2423816, 294215176884, 291447181317⟩,
  ⟨248, 3, 2423817, 2985215, 280447141345, 277570285636⟩,
  ⟨251, 3, 2985216, 3322460, 117279171775, 114565924960⟩,
  ⟨257, 3, 3322461, 3480227, 26471171775, 23794463829⟩]

private theorem hst_13_17 : statsWU 259 74 32 = (316437, 46659085, 15089547, 8229878833) := by decide +kernel
private theorem hpr_13_17 : checkProfile yB_lit yT_lit pB_13 pT_13 17 8 2 row_13_17 = true :=
  checkProfile_of_stats yStats_276 hst_13_17 (by decide +kernel)

private def row_13_18 : List AQInterval := [
  ⟨240, 3, 2273730, 2542052, 302767166675, 299962867226⟩,
  ⟨251, 3, 2542053, 3181457, 235039141345, 232180556680⟩,
  ⟨255, 3, 3181458, 3480227, 76455166675, 73741929517⟩]

private theorem hst_13_18 : statsWU 258 74 32 = (315018, 46291564, 15020324, 8134690894) := by decide +kernel
private theorem hpr_13_18 : checkProfile yB_lit yT_lit pB_13 pT_13 18 8 2 row_13_18 = true :=
  checkProfile_of_stats yStats_276 hst_13_18 (by decide +kernel)

private def row_13_19 : List AQInterval := [
  ⟨252, 3, 2401511, 3085358, 296143121345, 293195569958⟩,
  ⟨253, 3, 3085359, 3452906, 67335176884, 64658472157⟩,
  ⟨259, 3, 3452907, 3480227, 0, 0⟩]

private theorem hst_13_19 : statsWU 257 74 32 = (313599, 45925462, 14951101, 8040236578) := by decide +kernel
private theorem hpr_13_19 : checkProfile yB_lit yT_lit pB_13 pT_13 19 8 2 row_13_19 = true :=
  checkProfile_of_stats yStats_276 hst_13_19 (by decide +kernel)

private def row_13_20 : List AQInterval := [
  ⟨252, 3, 2529292, 3207256, 237927136320, 235051214121⟩,
  ⟨255, 3, 3207257, 3480227, 76319166675, 73605984240⟩]

private theorem hst_13_20 : statsWU 256 74 32 = (312180, 45560779, 14881878, 7946513047) := by decide +kernel
private theorem hpr_13_20 : checkProfile yB_lit yT_lit pB_13 pT_13 20 8 2 row_13_20 = true :=
  checkProfile_of_stats yStats_276 hst_13_20 (by decide +kernel)

private def row_13_21 : List AQInterval := [
  ⟨256, 3, 2657073, 3290139, 253231116390, 250284881574⟩,
  ⟨256, 3, 3290140, 3480227, 21903176884, 19244752858⟩]

private theorem hst_13_21 : statsWU 255 74 32 = (310761, 45197515, 14812655, 7853517463) := by decide +kernel
private theorem hpr_13_21 : checkProfile yB_lit yT_lit pB_13 pT_13 21 8 2 row_13_21 = true :=
  checkProfile_of_stats yStats_276 hst_13_21 (by decide +kernel)

private def row_13_22 : List AQInterval := [
  ⟨251, 3, 2784854, 3247854, 174695156506, 171909656017⟩,
  ⟨256, 3, 3247855, 3480227, 21855176884, 19196772172⟩]

private theorem hst_13_22 : statsWU 254 74 32 = (309342, 44835670, 14743432, 7761246988) := by decide +kernel
private theorem hpr_13_22 : checkProfile yB_lit yT_lit pB_13 pT_13 22 8 2 row_13_22 = true :=
  checkProfile_of_stats yStats_276 hst_13_22 (by decide +kernel)

private def row_13_23 : List AQInterval := [
  ⟨253, 3, 2912635, 3389690, 125047161585, 122297987511⟩,
  ⟨258, 3, 3389691, 3480227, 30583166675, 27888387263⟩]

private theorem hst_13_23 : statsWU 253 74 32 = (307923, 44475244, 14674209, 7669698784) := by decide +kernel
private theorem hpr_13_23 : checkProfile yB_lit yT_lit pB_13 pT_13 23 8 2 row_13_23 = true :=
  checkProfile_of_stats yStats_276 hst_13_23 (by decide +kernel)

private def row_13_24 : List AQInterval := [
  ⟨255, 3, 3040416, 3464878, 132743151439, 129958220713⟩,
  ⟨260, 3, 3464879, 3480227, 0, 0⟩]

private theorem hst_13_24 : statsWU 252 74 32 = (306504, 44116237, 14604986, 7578870013) := by decide +kernel
private theorem hpr_13_24 : checkProfile yB_lit yT_lit pB_13 pT_13 24 8 2 row_13_24 = true :=
  checkProfile_of_stats yStats_276 hst_13_24 (by decide +kernel)

private def row_13_25 : List AQInterval := [
  ⟨258, 3, 3168197, 3480227, 87335151439, 84568491757⟩]

private theorem hst_13_25 : statsWU 251 74 32 = (305085, 43758649, 14535763, 7488757837) := by decide +kernel
private theorem hpr_13_25 : checkProfile yB_lit yT_lit pB_13 pT_13 25 8 2 row_13_25 = true :=
  checkProfile_of_stats yStats_276 hst_13_25 (by decide +kernel)

private def group13 : List (ℕ × List AQInterval) := [(6, row_13_6), (7, row_13_7), (8, row_13_8), (9, row_13_9), (10, row_13_10), (11, row_13_11), (12, row_13_12), (13, row_13_13), (14, row_13_14), (15, row_13_15), (16, row_13_16), (17, row_13_17), (18, row_13_18), (19, row_13_19), (20, row_13_20), (21, row_13_21), (22, row_13_22), (23, row_13_23), (24, row_13_24), (25, row_13_25)]

theorem group13_ok : checkGroup 8 2 group13 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_13
  unfold group13
  refine checkGroup_go_cons rfl hpr_13_6 ?_
  refine checkGroup_go_cons rfl hpr_13_7 ?_
  refine checkGroup_go_cons rfl hpr_13_8 ?_
  refine checkGroup_go_cons rfl hpr_13_9 ?_
  refine checkGroup_go_cons rfl hpr_13_10 ?_
  refine checkGroup_go_cons rfl hpr_13_11 ?_
  refine checkGroup_go_cons rfl hpr_13_12 ?_
  refine checkGroup_go_cons rfl hpr_13_13 ?_
  refine checkGroup_go_cons rfl hpr_13_14 ?_
  refine checkGroup_go_cons rfl hpr_13_15 ?_
  refine checkGroup_go_cons rfl hpr_13_16 ?_
  refine checkGroup_go_cons rfl hpr_13_17 ?_
  refine checkGroup_go_cons rfl hpr_13_18 ?_
  refine checkGroup_go_cons rfl hpr_13_19 ?_
  refine checkGroup_go_cons rfl hpr_13_20 ?_
  refine checkGroup_go_cons rfl hpr_13_21 ?_
  refine checkGroup_go_cons rfl hpr_13_22 ?_
  refine checkGroup_go_cons rfl hpr_13_23 ?_
  refine checkGroup_go_cons rfl hpr_13_24 ?_
  refine checkGroup_go_cons rfl hpr_13_25 ?_
  exact checkGroup_go_nil

private def pB_14 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1407)) (.node (.leaf 2844) (.leaf 4322))) (.node (.node (.leaf 7192) (.leaf 10130)) (.node (.leaf 13137) (.leaf 17528)))) (.node (.node (.node (.leaf 22013) (.leaf 26601)) (.node (.leaf 32554) (.leaf 38632))) (.node (.node (.leaf 44837) (.leaf 52392)) (.node (.leaf 60094) (.leaf 67950))))) (.node (.node (.node (.node (.leaf 77133) (.leaf 86487)) (.node (.leaf 96015) (.leaf 106848))) (.node (.node (.leaf 117870) (.leaf 129086)) (.node (.leaf 141580) (.leaf 154280)))) (.node (.node (.node (.leaf 167190) (.leaf 181349)) (.node (.leaf 195728) (.leaf 210330))) (.node (.node (.leaf 226149) (.leaf 242199)) (.node (.leaf 258482) (.leaf 275947)))))) (.node (.node (.node (.node (.node (.leaf 293651) (.leaf 311596)) (.node (.leaf 330686) (.leaf 350023))) (.node (.node (.leaf 369607) (.leaf 390300)) (.node (.leaf 411245) (.leaf 432445)))) (.node (.node (.node (.leaf 454714) (.leaf 477243)) (.node (.leaf 500030) (.leaf 523850))) (.node (.node (.leaf 547932) (.leaf 572280)) (.node (.leaf 597618) (.leaf 623226))))) (.node (.node (.node (.node (.leaf 649100) (.leaf 675928)) (.node (.leaf 703025) (.leaf 730396))) (.node (.node (.leaf 758675) (.leaf 787231)) (.node (.leaf 816058) (.leaf 845757)))) (.node (.node (.node (.leaf 875729) (.leaf 905980)) (.node (.leaf 937055) (.leaf 968411))) (.node (.node (.leaf 1000042) (.leaf 1032461)) (.node (.leaf 1065157) (.leaf 1098136))))))) (.node (.node (.node (.node (.node (.node (.leaf 1131855) (.leaf 1165859)) (.node (.leaf 1200142) (.leaf 1235129))) (.node (.node (.leaf 1270397) (.leaf 1305952)) (.node (.leaf 1342163) (.leaf 1378663)))) (.node (.node (.node (.leaf 1415446) (.leaf 1452849)) (.node (.leaf 1490537) (.leaf 1528516))) (.node (.node (.leaf 1567067) (.leaf 1605911)) (.node (.leaf 1645042) (.leaf 1684709))))) (.node (.node (.node (.node (.leaf 1724665) (.leaf 1764916)) (.node (.leaf 1805655) (.leaf 1846691))) (.node (.node (.leaf 1888018) (.leaf 1929797)) (.node (.leaf 1971869) (.leaf 2014240)))) (.node (.node (.node (.leaf 2057015) (.leaf 2100091)) (.node (.leaf 2143462) (.leaf 2187201))) (.node (.node (.leaf 2231237) (.leaf 2275576)) (.node (.leaf 2320235) (.leaf 2365199)))))) (.node (.node (.node (.node (.node (.leaf 2410462) (.leaf 2456009)) (.node (.leaf 2501858) (.leaf 2547970))) (.node (.node (.leaf 2594363) (.leaf 2641023)) (.node (.leaf 2687943) (.leaf 2735109)))) (.node (.node (.node (.leaf 2782540) (.leaf 2830196)) (.node (.leaf 2878096) (.leaf 2926227))) (.node (.node (.leaf 2974581) (.leaf 3023145)) (.node (.leaf 3071939) (.leaf 3120922))))) (.node (.node (.node (.node (.leaf 3170114) (.leaf 3219503)) (.node (.leaf 3269080) (.leaf 3318833))) (.node (.node (.leaf 3368783) (.leaf 3418888)) (.node (.leaf 3469169) (.leaf 3519615)))) (.node (.node (.node (.leaf 3570216) (.leaf 3620962)) (.node (.leaf 3671843) (.leaf 3722850))) (.node (.node (.leaf 3773974) (.leaf 3825206)) (.node (.leaf 3876538) (.leaf 3927962)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3979470) (.leaf 4031055)) (.node (.leaf 4082710) (.leaf 4134428))) (.node (.node (.leaf 4186203) (.leaf 4238029)) (.node (.leaf 4289900) (.leaf 4341811)))) (.node (.node (.node (.leaf 4393757) (.leaf 4445733)) (.node (.leaf 4497735) (.leaf 4549759))) (.node (.node (.leaf 4601801) (.leaf 4653858)) (.node (.leaf 4705927) (.leaf 4758005))))) (.node (.node (.node (.node (.leaf 4810090) (.leaf 4862180)) (.node (.leaf 4914273) (.leaf 4966368))) (.node (.node (.leaf 5018464) (.leaf 5070560)) (.node (.leaf 5122656) (.leaf 5174752)))) (.node (.node (.node (.leaf 5226848) (.leaf 5278944)) (.node (.leaf 5331040) (.leaf 5383136))) (.node (.node (.leaf 5435232) (.leaf 5487328)) (.node (.leaf 5539424) (.leaf 5591520)))))) (.node (.node (.node (.node (.node (.leaf 5643616) (.leaf 5695712)) (.node (.leaf 5747808) (.leaf 5799904))) (.node (.node (.leaf 5852000) (.leaf 5904096)) (.node (.leaf 5956192) (.leaf 6008288)))) (.node (.node (.node (.leaf 6060384) (.leaf 6112480)) (.node (.leaf 6164576) (.leaf 6216672))) (.node (.node (.leaf 6268768) (.leaf 6320864)) (.node (.leaf 6372960) (.leaf 6425056))))) (.node (.node (.node (.node (.leaf 6477152) (.leaf 6529248)) (.node (.leaf 6581344) (.leaf 6633440))) (.node (.node (.leaf 6685536) (.leaf 6737632)) (.node (.leaf 6789728) (.leaf 6841824)))) (.node (.node (.node (.leaf 6893920) (.leaf 6946016)) (.node (.leaf 6998112) (.leaf 7050208))) (.node (.node (.leaf 7102304) (.leaf 7154400)) (.node (.leaf 7206496) (.leaf 7258592))))))) (.node (.node (.node (.node (.node (.node (.leaf 7310688) (.leaf 7362784)) (.node (.leaf 7414880) (.leaf 7466976))) (.node (.node (.leaf 7519072) (.leaf 7571168)) (.node (.leaf 7623264) (.leaf 7675360)))) (.node (.node (.node (.leaf 7727456) (.leaf 7779552)) (.node (.leaf 7831648) (.leaf 7883744))) (.node (.node (.leaf 7935840) (.leaf 7987936)) (.node (.leaf 8040032) (.leaf 8092128))))) (.node (.node (.node (.node (.leaf 8144224) (.leaf 8196320)) (.node (.leaf 8248416) (.leaf 8300512))) (.node (.node (.leaf 8352608) (.leaf 8404704)) (.node (.leaf 8456800) (.leaf 8508896)))) (.node (.node (.node (.leaf 8560992) (.leaf 8613088)) (.node (.leaf 8665184) (.leaf 8717280))) (.node (.node (.leaf 8769376) (.leaf 8821472)) (.node (.leaf 8873568) (.leaf 8925664)))))) (.node (.node (.node (.node (.node (.leaf 8977760) (.leaf 9029856)) (.node (.leaf 9081952) (.leaf 9134048))) (.node (.node (.leaf 9186144) (.leaf 9238240)) (.node (.leaf 9290336) (.leaf 9342432)))) (.node (.node (.node (.leaf 9394528) (.leaf 9446624)) (.node (.leaf 9498720) (.leaf 9550816))) (.node (.node (.leaf 9602912) (.leaf 9655008)) (.node (.leaf 9707104) (.leaf 9759200))))) (.node (.node (.node (.node (.leaf 9811296) (.leaf 9863392)) (.node (.leaf 9915488) (.leaf 9967584))) (.node (.node (.leaf 10019680) (.leaf 10071776)) (.node (.leaf 10123872) (.leaf 10175968)))) (.node (.node (.node (.leaf 10228064) (.leaf 10280160)) (.node (.leaf 10332256) (.leaf 10384352))) (.node (.node (.leaf 10436448) (.leaf 10488544)) (.node (.leaf 10540640) (.leaf 10592736))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10644832) (.leaf 10696928)) (.node (.leaf 10749024) (.leaf 10801120))) (.node (.node (.leaf 10853216) (.leaf 10905312)) (.node (.leaf 10957408) (.leaf 11009504)))) (.node (.node (.node (.leaf 11061600) (.leaf 11113696)) (.node (.leaf 11165792) (.leaf 11217888))) (.node (.node (.leaf 11269984) (.leaf 11322080)) (.node (.leaf 11374176) (.leaf 11426272))))) (.node (.node (.node (.node (.leaf 11478368) (.leaf 11530464)) (.node (.leaf 11582560) (.leaf 11634656))) (.node (.node (.leaf 11686752) (.leaf 11738848)) (.node (.leaf 11790944) (.leaf 11843040)))) (.node (.node (.node (.leaf 11895136) (.leaf 11947232)) (.node (.leaf 11999328) (.leaf 12051424))) (.node (.node (.leaf 12103520) (.leaf 12155616)) (.node (.leaf 12207712) (.leaf 12259808)))))) (.node (.node (.node (.node (.node (.leaf 12311904) (.leaf 12364000)) (.node (.leaf 12416096) (.leaf 12468192))) (.node (.node (.leaf 12520288) (.leaf 12572384)) (.node (.leaf 12624480) (.leaf 12676576)))) (.node (.node (.node (.leaf 12728672) (.leaf 12780768)) (.node (.leaf 12832864) (.leaf 12884960))) (.node (.node (.leaf 12937056) (.leaf 12989152)) (.node (.leaf 13041248) (.leaf 13093344))))) (.node (.node (.node (.node (.leaf 13145440) (.leaf 13197536)) (.node (.leaf 13249632) (.leaf 13301728))) (.node (.node (.leaf 13353824) (.leaf 13405920)) (.node (.leaf 13458016) (.leaf 13510112)))) (.node (.node (.node (.leaf 13562208) (.leaf 13614304)) (.node (.leaf 13666400) (.leaf 13718496))) (.node (.node (.leaf 13770592) (.leaf 13822688)) (.node (.leaf 13874784) (.leaf 13926880))))))) (.node (.node (.node (.node (.node (.node (.leaf 13978976) (.leaf 14031072)) (.node (.leaf 14083168) (.leaf 14135264))) (.node (.node (.leaf 14187360) (.leaf 14239456)) (.node (.leaf 14291552) (.leaf 14343648)))) (.node (.node (.node (.leaf 14395744) (.leaf 14447840)) (.node (.leaf 14499936) (.leaf 14552032))) (.node (.node (.leaf 14604128) (.leaf 14656224)) (.node (.leaf 14708320) (.leaf 14760416))))) (.node (.node (.node (.node (.leaf 14812512) (.leaf 14864608)) (.node (.leaf 14916704) (.leaf 14968800))) (.node (.node (.leaf 15020896) (.leaf 15072992)) (.node (.leaf 15125088) (.leaf 15177184)))) (.node (.node (.node (.leaf 15229280) (.leaf 15281376)) (.node (.leaf 15333472) (.leaf 15385568))) (.node (.node (.leaf 15437664) (.leaf 15489760)) (.node (.leaf 15541856) (.leaf 15593952)))))) (.node (.node (.node (.node (.node (.leaf 15646048) (.leaf 15698144)) (.node (.leaf 15750240) (.leaf 15802336))) (.node (.node (.leaf 15854432) (.leaf 15906528)) (.node (.leaf 15958624) (.leaf 16010720)))) (.node (.node (.node (.leaf 16062816) (.leaf 16114912)) (.node (.leaf 16167008) (.leaf 16219104))) (.node (.node (.leaf 16271200) (.leaf 16323296)) (.node (.leaf 16375392) (.leaf 16427488))))) (.node (.node (.node (.node (.leaf 16479584) (.leaf 16531680)) (.node (.leaf 16583776) (.leaf 16635872))) (.node (.node (.leaf 16687968) (.leaf 16740064)) (.node (.leaf 16792160) (.leaf 16844256)))) (.node (.node (.node (.leaf 16896352) (.leaf 16948448)) (.node (.leaf 17000544) (.leaf 17052640))) (.node (.node (.leaf 17104736) (.leaf 17156832)) (.node (.leaf 17208928) (.leaf 17261024)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17313120) (.leaf 17365216)) (.node (.leaf 17417312) (.leaf 17469408))) (.node (.node (.leaf 17521504) (.leaf 17573600)) (.node (.leaf 17625696) (.leaf 17677792)))) (.node (.node (.node (.leaf 17729888) (.leaf 17781984)) (.node (.leaf 17834080) (.leaf 17886176))) (.node (.node (.leaf 17938272) (.leaf 17990368)) (.node (.leaf 18042464) (.leaf 18094560))))) (.node (.node (.node (.node (.leaf 18146656) (.leaf 18198752)) (.node (.leaf 18250848) (.leaf 18302944))) (.node (.node (.leaf 18355040) (.leaf 18407136)) (.node (.leaf 18459232) (.leaf 18511328)))) (.node (.node (.node (.leaf 18563424) (.leaf 18615520)) (.node (.leaf 18667616) (.leaf 18719712))) (.node (.node (.leaf 18771808) (.leaf 18823904)) (.node (.leaf 18876000) (.leaf 18928096)))))) (.node (.node (.node (.node (.node (.leaf 18980192) (.leaf 19032288)) (.node (.leaf 19084384) (.leaf 19136480))) (.node (.node (.leaf 19188576) (.leaf 19240672)) (.node (.leaf 19292768) (.leaf 19344864)))) (.node (.node (.node (.leaf 19396960) (.leaf 19449056)) (.node (.leaf 19501152) (.leaf 19553248))) (.node (.node (.leaf 19605344) (.leaf 19657440)) (.node (.leaf 19709536) (.leaf 19761632))))) (.node (.node (.node (.node (.leaf 19813728) (.leaf 19865824)) (.node (.leaf 19917920) (.leaf 19970016))) (.node (.node (.leaf 20022112) (.leaf 20074208)) (.node (.leaf 20126304) (.leaf 20178400)))) (.node (.node (.node (.leaf 20230496) (.leaf 20282592)) (.node (.leaf 20334688) (.leaf 20386784))) (.node (.node (.leaf 20438880) (.leaf 20490976)) (.node (.leaf 20543072) (.leaf 20595168))))))) (.node (.node (.node (.node (.node (.node (.leaf 20647264) (.leaf 20699360)) (.node (.leaf 20751456) (.leaf 20803552))) (.node (.node (.leaf 20855648) (.leaf 20907744)) (.node (.leaf 20959840) (.leaf 21011936)))) (.node (.node (.node (.leaf 21064032) (.leaf 21116128)) (.node (.leaf 21168224) (.leaf 21220320))) (.node (.node (.leaf 21272416) (.leaf 21324512)) (.node (.leaf 21376608) (.leaf 21428704))))) (.node (.node (.node (.node (.leaf 21480800) (.leaf 21532896)) (.node (.leaf 21584992) (.leaf 21637088))) (.node (.node (.leaf 21689184) (.leaf 21741280)) (.node (.leaf 21793376) (.leaf 21845472)))) (.node (.node (.node (.leaf 21897568) (.leaf 21949664)) (.node (.leaf 22001760) (.leaf 22053856))) (.node (.node (.leaf 22105952) (.leaf 22158048)) (.node (.leaf 22210144) (.leaf 22262240)))))) (.node (.node (.node (.node (.node (.leaf 22314336) (.leaf 22366432)) (.node (.leaf 22418528) (.leaf 22470624))) (.node (.node (.leaf 22522720) (.leaf 22574816)) (.node (.leaf 22626912) (.leaf 22679008)))) (.node (.node (.node (.leaf 22731104) (.leaf 22783200)) (.node (.leaf 22835296) (.leaf 22887392))) (.node (.node (.leaf 22939488) (.leaf 22991584)) (.node (.leaf 23043680) (.leaf 23095776))))) (.node (.node (.node (.node (.leaf 23147872) (.leaf 23199968)) (.node (.leaf 23252064) (.leaf 23304160))) (.node (.node (.leaf 23356256) (.leaf 23408352)) (.node (.leaf 23460448) (.leaf 23512544)))) (.node (.node (.node (.leaf 23564640) (.leaf 23616736)) (.node (.leaf 23668832) (.leaf 23720928))) (.node (.node (.leaf 23773024) (.leaf 23825120)) (.node (.leaf 23877216) (.leaf 23929312))))))))))
private def pT_14 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21944)) (.node (.leaf 24528) (.leaf 27331))) (.node (.node (.leaf 30365) (.leaf 33640)) (.node (.leaf 37169) (.leaf 40961)))) (.node (.node (.node (.leaf 45030) (.leaf 49385)) (.node (.leaf 54040) (.leaf 59004))) (.node (.node (.leaf 64292) (.leaf 69912)) (.node (.leaf 75880) (.leaf 82204))))) (.node (.node (.node (.node (.leaf 88900) (.leaf 95976)) (.node (.leaf 103449) (.leaf 111326))) (.node (.node (.leaf 119625) (.leaf 128353)) (.node (.leaf 137528) (.leaf 147157)))) (.node (.node (.node (.leaf 157259) (.leaf 167840)) (.node (.leaf 178919) (.leaf 190503))) (.node (.node (.leaf 202610) (.leaf 215247)) (.node (.leaf 228433) (.leaf 242174))))))) (.node (.node (.node (.node (.node (.node (.leaf 256489) (.leaf 271385)) (.node (.leaf 286880) (.leaf 302981))) (.node (.node (.leaf 319707) (.leaf 337064)) (.node (.leaf 355071) (.leaf 373735)))) (.node (.node (.node (.leaf 393074) (.leaf 413095)) (.node (.leaf 433817) (.leaf 455246))) (.node (.node (.leaf 477401) (.leaf 500289)) (.node (.leaf 523928) (.leaf 548325))))) (.node (.node (.node (.node (.leaf 573499) (.leaf 599456)) (.node (.leaf 626215) (.leaf 653783))) (.node (.node (.leaf 682178) (.leaf 711407)) (.node (.leaf 741489) (.leaf 772430)))) (.node (.node (.node (.leaf 804249) (.leaf 836953)) (.node (.leaf 870560) (.leaf 905077))) (.node (.node (.leaf 940523) (.leaf 976904)) (.node (.leaf 1014239) (.leaf 1052535)))))) (.node (.node (.node (.node (.node (.leaf 1091810) (.leaf 1132071)) (.node (.leaf 1173336) (.leaf 1215612))) (.node (.node (.leaf 1258916) (.leaf 1303256)) (.node (.leaf 1348648) (.leaf 1395100)))) (.node (.node (.node (.leaf 1442628) (.leaf 1491240)) (.node (.leaf 1540951) (.leaf 1591770))) (.node (.node (.leaf 1643711) (.leaf 1696783)) (.node (.leaf 1751000) (.leaf 1806371))))) (.node (.node (.node (.node (.leaf 1862909) (.leaf 1920624)) (.node (.leaf 1979528) (.leaf 2039631))) (.node (.node (.leaf 2100945) (.leaf 2163480)) (.node (.leaf 2227247) (.leaf 2292257)))) (.node (.node (.node (.leaf 2358520) (.leaf 2426046)) (.node (.leaf 2494845) (.leaf 2564926))) (.node (.node (.leaf 2636298) (.leaf 2708970)) (.node (.leaf 2782950) (.leaf 2858246)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2934866) (.leaf 3012817)) (.node (.leaf 3092106) (.leaf 3172740))) (.node (.node (.leaf 3254725) (.leaf 3338067)) (.node (.leaf 3422772) (.leaf 3508845)))) (.node (.node (.node (.leaf 3596291) (.leaf 3685115)) (.node (.leaf 3775321) (.leaf 3866913))) (.node (.node (.leaf 3959895) (.leaf 4054270)) (.node (.leaf 4150041) (.leaf 4247211))))) (.node (.node (.node (.node (.leaf 4345782) (.leaf 4445756)) (.node (.leaf 4547135) (.leaf 4649920))) (.node (.node (.leaf 4754112) (.leaf 4859712)) (.node (.leaf 4966720) (.leaf 5075136)))) (.node (.node (.node (.leaf 5184960) (.leaf 5296192)) (.node (.leaf 5408832) (.leaf 5522880))) (.node (.node (.leaf 5638336) (.leaf 5755200)) (.node (.leaf 5873472) (.leaf 5993152)))))) (.node (.node (.node (.node (.node (.leaf 6114240) (.leaf 6236736)) (.node (.leaf 6360640) (.leaf 6485952))) (.node (.node (.leaf 6612672) (.leaf 6740800)) (.node (.leaf 6870336) (.leaf 7001280)))) (.node (.node (.node (.leaf 7133632) (.leaf 7267392)) (.node (.leaf 7402560) (.leaf 7539136))) (.node (.node (.leaf 7677120) (.leaf 7816512)) (.node (.leaf 7957312) (.leaf 8099520))))) (.node (.node (.node (.node (.leaf 8243136) (.leaf 8388160)) (.node (.leaf 8534592) (.leaf 8682432))) (.node (.node (.leaf 8831680) (.leaf 8982336)) (.node (.leaf 9134400) (.leaf 9287872)))) (.node (.node (.node (.leaf 9442752) (.leaf 9599040)) (.node (.leaf 9756736) (.leaf 9915840))) (.node (.node (.leaf 10076352) (.leaf 10238272)) (.node (.leaf 10401600) (.leaf 10566336))))))) (.node (.node (.node (.node (.node (.node (.leaf 10732480) (.leaf 10900032)) (.node (.leaf 11068992) (.leaf 11239360))) (.node (.node (.leaf 11411136) (.leaf 11584320)) (.node (.leaf 11758912) (.leaf 11934912)))) (.node (.node (.node (.leaf 12112320) (.leaf 12291136)) (.node (.leaf 12471360) (.leaf 12652992))) (.node (.node (.leaf 12836032) (.leaf 13020480)) (.node (.leaf 13206336) (.leaf 13393600))))) (.node (.node (.node (.node (.leaf 13582272) (.leaf 13772352)) (.node (.leaf 13963840) (.leaf 14156736))) (.node (.node (.leaf 14351040) (.leaf 14546752)) (.node (.leaf 14743872) (.leaf 14942400)))) (.node (.node (.node (.leaf 15142336) (.leaf 15343680)) (.node (.leaf 15546432) (.leaf 15750592))) (.node (.node (.leaf 15956160) (.leaf 16163136)) (.node (.leaf 16371520) (.leaf 16581312)))))) (.node (.node (.node (.node (.node (.leaf 16792512) (.leaf 17005120)) (.node (.leaf 17219136) (.leaf 17434560))) (.node (.node (.leaf 17651392) (.leaf 17869632)) (.node (.leaf 18089280) (.leaf 18310336)))) (.node (.node (.node (.leaf 18532800) (.leaf 18756672)) (.node (.leaf 18981952) (.leaf 19208640))) (.node (.node (.leaf 19436736) (.leaf 19666240)) (.node (.leaf 19897152) (.leaf 20129472))))) (.node (.node (.node (.node (.leaf 20363200) (.leaf 20598336)) (.node (.leaf 20834880) (.leaf 21072832))) (.node (.node (.leaf 21312192) (.leaf 21552960)) (.node (.leaf 21795136) (.leaf 22038720)))) (.node (.node (.node (.leaf 22283712) (.leaf 22530112)) (.node (.leaf 22777920) (.leaf 23027136))) (.node (.node (.leaf 23277760) (.leaf 23529792)) (.node (.leaf 23783232) (.leaf 24038080))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24294336) (.leaf 24552000)) (.node (.leaf 24811072) (.leaf 25071552))) (.node (.node (.leaf 25333440) (.leaf 25596736)) (.node (.leaf 25861440) (.leaf 26127552)))) (.node (.node (.node (.leaf 26395072) (.leaf 26664000)) (.node (.leaf 26934336) (.leaf 27206080))) (.node (.node (.leaf 27479232) (.leaf 27753792)) (.node (.leaf 28029760) (.leaf 28307136))))) (.node (.node (.node (.node (.leaf 28585920) (.leaf 28866112)) (.node (.leaf 29147712) (.leaf 29430720))) (.node (.node (.leaf 29715136) (.leaf 30000960)) (.node (.leaf 30288192) (.leaf 30576832)))) (.node (.node (.node (.leaf 30866880) (.leaf 31158336)) (.node (.leaf 31451200) (.leaf 31745472))) (.node (.node (.leaf 32041152) (.leaf 32338240)) (.node (.leaf 32636736) (.leaf 32936640)))))) (.node (.node (.node (.node (.node (.leaf 33237952) (.leaf 33540672)) (.node (.leaf 33844800) (.leaf 34150336))) (.node (.node (.leaf 34457280) (.leaf 34765632)) (.node (.leaf 35075392) (.leaf 35386560)))) (.node (.node (.node (.leaf 35699136) (.leaf 36013120)) (.node (.leaf 36328512) (.leaf 36645312))) (.node (.node (.leaf 36963520) (.leaf 37283136)) (.node (.leaf 37604160) (.leaf 37926592))))) (.node (.node (.node (.node (.leaf 38250432) (.leaf 38575680)) (.node (.leaf 38902336) (.leaf 39230400))) (.node (.node (.leaf 39559872) (.leaf 39890752)) (.node (.leaf 40223040) (.leaf 40556736)))) (.node (.node (.node (.leaf 40891840) (.leaf 41228352)) (.node (.leaf 41566272) (.leaf 41905600))) (.node (.node (.leaf 42246336) (.leaf 42588480)) (.node (.leaf 42932032) (.leaf 43276992))))))) (.node (.node (.node (.node (.node (.node (.leaf 43623360) (.leaf 43971136)) (.node (.leaf 44320320) (.leaf 44670912))) (.node (.node (.leaf 45022912) (.leaf 45376320)) (.node (.leaf 45731136) (.leaf 46087360)))) (.node (.node (.node (.leaf 46444992) (.leaf 46804032)) (.node (.leaf 47164480) (.leaf 47526336))) (.node (.node (.leaf 47889600) (.leaf 48254272)) (.node (.leaf 48620352) (.leaf 48987840))))) (.node (.node (.node (.node (.leaf 49356736) (.leaf 49727040)) (.node (.leaf 50098752) (.leaf 50471872))) (.node (.node (.leaf 50846400) (.leaf 51222336)) (.node (.leaf 51599680) (.leaf 51978432)))) (.node (.node (.node (.leaf 52358592) (.leaf 52740160)) (.node (.leaf 53123136) (.leaf 53507520))) (.node (.node (.leaf 53893312) (.leaf 54280512)) (.node (.leaf 54669120) (.leaf 55059136)))))) (.node (.node (.node (.node (.node (.leaf 55450560) (.leaf 55843392)) (.node (.leaf 56237632) (.leaf 56633280))) (.node (.node (.leaf 57030336) (.leaf 57428800)) (.node (.leaf 57828672) (.leaf 58229952)))) (.node (.node (.node (.leaf 58632640) (.leaf 59036736)) (.node (.leaf 59442240) (.leaf 59849152))) (.node (.node (.leaf 60257472) (.leaf 60667200)) (.node (.leaf 61078336) (.leaf 61490880))))) (.node (.node (.node (.node (.leaf 61904832) (.leaf 62320192)) (.node (.leaf 62736960) (.leaf 63155136))) (.node (.node (.leaf 63574720) (.leaf 63995712)) (.node (.leaf 64418112) (.leaf 64841920)))) (.node (.node (.node (.leaf 65267136) (.leaf 65693760)) (.node (.leaf 66121792) (.leaf 66551232))) (.node (.node (.leaf 66982080) (.leaf 67414336)) (.node (.leaf 67848000) (.leaf 68283072)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 68719552) (.leaf 69157440)) (.node (.leaf 69596736) (.leaf 70037440))) (.node (.node (.leaf 70479552) (.leaf 70923072)) (.node (.leaf 71368000) (.leaf 71814336)))) (.node (.node (.node (.leaf 72262080) (.leaf 72711232)) (.node (.leaf 73161792) (.leaf 73613760))) (.node (.node (.leaf 74067136) (.leaf 74521920)) (.node (.leaf 74978112) (.leaf 75435712))))) (.node (.node (.node (.node (.leaf 75894720) (.leaf 76355136)) (.node (.leaf 76816960) (.leaf 77280192))) (.node (.node (.leaf 77744832) (.leaf 78210880)) (.node (.leaf 78678336) (.leaf 79147200)))) (.node (.node (.node (.leaf 79617472) (.leaf 80089152)) (.node (.leaf 80562240) (.leaf 81036736))) (.node (.node (.leaf 81512640) (.leaf 81989952)) (.node (.leaf 82468672) (.leaf 82948800)))))) (.node (.node (.node (.node (.node (.leaf 83430336) (.leaf 83913280)) (.node (.leaf 84397632) (.leaf 84883392))) (.node (.node (.leaf 85370560) (.leaf 85859136)) (.node (.leaf 86349120) (.leaf 86840512)))) (.node (.node (.node (.leaf 87333312) (.leaf 87827520)) (.node (.leaf 88323136) (.leaf 88820160))) (.node (.node (.leaf 89318592) (.leaf 89818432)) (.node (.leaf 90319680) (.leaf 90822336))))) (.node (.node (.node (.node (.leaf 91326400) (.leaf 91831872)) (.node (.leaf 92338752) (.leaf 92847040))) (.node (.node (.leaf 93356736) (.leaf 93867840)) (.node (.leaf 94380352) (.leaf 94894272)))) (.node (.node (.node (.leaf 95409600) (.leaf 95926336)) (.node (.leaf 96444480) (.leaf 96964032))) (.node (.node (.leaf 97484992) (.leaf 98007360)) (.node (.leaf 98531136) (.leaf 99056320))))))) (.node (.node (.node (.node (.node (.node (.leaf 99582912) (.leaf 100110912)) (.node (.leaf 100640320) (.leaf 101171136))) (.node (.node (.leaf 101703360) (.leaf 102236992)) (.node (.leaf 102772032) (.leaf 103308480)))) (.node (.node (.node (.leaf 103846336) (.leaf 104385600)) (.node (.leaf 104926272) (.leaf 105468352))) (.node (.node (.leaf 106011840) (.leaf 106556736)) (.node (.leaf 107103040) (.leaf 107650752))))) (.node (.node (.node (.node (.leaf 108199872) (.leaf 108750400)) (.node (.leaf 109302336) (.leaf 109855680))) (.node (.node (.leaf 110410432) (.leaf 110966592)) (.node (.leaf 111524160) (.leaf 112083136)))) (.node (.node (.node (.leaf 112643520) (.leaf 113205312)) (.node (.leaf 113768512) (.leaf 114333120))) (.node (.node (.leaf 114899136) (.leaf 115466560)) (.node (.leaf 116035392) (.leaf 116605632)))))) (.node (.node (.node (.node (.node (.leaf 117177280) (.leaf 117750336)) (.node (.leaf 118324800) (.leaf 118900672))) (.node (.node (.leaf 119477952) (.leaf 120056640)) (.node (.leaf 120636736) (.leaf 121218240)))) (.node (.node (.node (.leaf 121801152) (.leaf 122385472)) (.node (.leaf 122971200) (.leaf 123558336))) (.node (.node (.leaf 124146880) (.leaf 124736832)) (.node (.leaf 125328192) (.leaf 125920960))))) (.node (.node (.node (.node (.leaf 126515136) (.leaf 127110720)) (.node (.leaf 127707712) (.leaf 128306112))) (.node (.node (.leaf 128905920) (.leaf 129507136)) (.node (.leaf 130109760) (.leaf 130713792)))) (.node (.node (.node (.leaf 131319232) (.leaf 131926080)) (.node (.leaf 132534336) (.leaf 133144000))) (.node (.node (.leaf 133755072) (.leaf 134367552)) (.node (.leaf 134981440) (.leaf 135596736))))))))))

private theorem hpT_14 : buildWUTables (W_BIG - 8) (U_BIG - 3) = (pB_14, pT_14) := by decide +kernel

private def row_14_5 : List AQInterval := [
  ⟨225, 5, 612577, 855353, 0, 0⟩,
  ⟨234, 4, 855354, 1506937, 238454798958, 234492696027⟩,
  ⟨236, 4, 1506938, 1801348, 0, 0⟩,
  ⟨243, 4, 1801349, 2017563, 0, 0⟩,
  ⟨233, 3, 2017564, 2288019, 277927187125, 275198711221⟩,
  ⟨214, 1, 2288020, 3480227, 1226911723924, 1225529356564⟩]

private theorem hst_14_5 : statsWU 271 74 31 = (330880, 50781984, 15741968, 9357191712) := by decide +kernel
private theorem hpr_14_5 : checkProfile yB_lit yT_lit pB_14 pT_14 5 8 3 row_14_5 = true :=
  checkProfile_of_stats yStats_276 hst_14_5 (by decide +kernel)

private def row_14_6 : List AQInterval := [
  ⟨228, 5, 740358, 857623, 0, 0⟩,
  ⟨238, 4, 857624, 1338792, 246606773256, 242558655426⟩,
  ⟨232, 4, 1338793, 1642321, 36974892302, 33394334222⟩,
  ⟨239, 4, 1642322, 1897825, 0, 0⟩,
  ⟨245, 4, 1897826, 2065514, 0, 0⟩,
  ⟨237, 3, 2065515, 2481537, 294551166675, 291750173139⟩,
  ⟨214, 1, 2481538, 3480227, 1195479725627, 1194115487675⟩]

private theorem hst_14_6 : statsWU 270 74 31 = (329472, 50400416, 15673504, 9253786784) := by decide +kernel
private theorem hpr_14_6 : checkProfile yB_lit yT_lit pB_14 pT_14 6 8 3 row_14_6 = true :=
  checkProfile_of_stats yStats_276 hst_14_6 (by decide +kernel)

private def row_14_7 : List AQInterval := [
  ⟨238, 4, 868139, 1446828, 243518773256, 239471897960⟩,
  ⟨234, 4, 1446829, 1725696, 0, 0⟩,
  ⟨241, 4, 1725697, 1955814, 0, 0⟩,
  ⟨246, 4, 1955815, 2084720, 0, 0⟩,
  ⟨238, 3, 2084721, 2501193, 298887161585, 296068038641⟩,
  ⟨240, 3, 2501194, 2713414, 191879182001, 189168835505⟩,
  ⟨217, 1, 2713415, 3480227, 0, 0⟩]

private theorem hst_14_7 : statsWU 269 74 31 = (328064, 50020256, 15605040, 9151143584) := by decide +kernel
private theorem hpr_14_7 : checkProfile yB_lit yT_lit pB_14 pT_14 7 8 3 row_14_7 = true :=
  checkProfile_of_stats yStats_276 hst_14_7 (by decide +kernel)

private def row_14_8 : List AQInterval := [
  ⟨230, 4, 995920, 1485856, 161070851780, 157309920254⟩,
  ⟨235, 4, 1485857, 1759158, 0, 0⟩,
  ⟨242, 4, 1759159, 1981650, 0, 0⟩,
  ⟨246, 4, 1981651, 2081367, 0, 0⟩,
  ⟨234, 3, 2081368, 2250682, 281991182001, 279244576689⟩,
  ⟨243, 3, 2250683, 2781415, 262775151439, 259937899087⟩,
  ⟨246, 3, 2781416, 3087212, 101767182001, 99093094321⟩,
  ⟨227, 1, 3087213, 3480227, 0, 0⟩]

private theorem hst_14_8 : statsWU 268 74 31 = (326656, 49641504, 15536576, 9049259296) := by decide +kernel
private theorem hpr_14_8 : checkProfile yB_lit yT_lit pB_14 pT_14 8 8 3 row_14_8 = true :=
  checkProfile_of_stats yStats_276 hst_14_8 (by decide +kernel)

private def row_14_9 : List AQInterval := [
  ⟨232, 4, 1123701, 1597049, 100718865219, 97025477970⟩,
  ⟨238, 4, 1597050, 1858512, 0, 0⟩,
  ⟨244, 4, 1858513, 2031440, 0, 0⟩,
  ⟨236, 3, 2031441, 2368026, 290295171775, 287512307647⟩,
  ⟨236, 3, 2368027, 2431194, 175879202529, 173241373665⟩,
  ⟨247, 3, 2431195, 3005659, 222335146385, 219497897252⟩,
  ⟨252, 3, 3005660, 3398337, 69271166675, 66560820179⟩,
  ⟨203, 0, 3398338, 3480227, 0, 0⟩]

private theorem hst_14_9 : statsWU 267 74 31 = (325248, 49264160, 15468112, 8948131104) := by decide +kernel
private theorem hpr_14_9 : checkProfile yB_lit yT_lit pB_14 pT_14 9 8 3 row_14_9 = true :=
  checkProfile_of_stats yStats_276 hst_14_9 (by decide +kernel)

private def row_14_10 : List AQInterval := [
  ⟨235, 4, 1251482, 1685151, 105926845091, 102166570241⟩,
  ⟨240, 4, 1685152, 1918174, 0, 0⟩,
  ⟨245, 4, 1918175, 2052111, 0, 0⟩,
  ⟨234, 3, 2052112, 2238861, 281991182001, 279244576689⟩,
  ⟨239, 3, 2238862, 2580965, 245239171775, 242474437055⟩,
  ⟨247, 3, 2580966, 3071551, 163719161585, 160954426865⟩,
  ⟨253, 3, 3071552, 3480227, 15775176884, 13119218612⟩]

private theorem hst_14_10 : statsWU 266 74 31 = (323840, 48888224, 15399648, 8847756192) := by decide +kernel
private theorem hpr_14_10 : checkProfile yB_lit yT_lit pB_14 pT_14 10 8 3 row_14_10 = true :=
  checkProfile_of_stats yStats_276 hst_14_10 (by decide +kernel)

private def row_14_11 : List AQInterval := [
  ⟨238, 4, 1379263, 1822743, 47686851780, 43971543141⟩,
  ⟨243, 4, 1822744, 1999592, 0, 0⟩,
  ⟨247, 4, 1999593, 2088153, 0, 0⟩,
  ⟨234, 3, 2088154, 2232098, 281991182001, 279244576689⟩,
  ⟨243, 3, 2232099, 2762383, 262695151439, 259857931277⟩,
  ⟨248, 3, 2762384, 3166017, 110071171775, 107360825279⟩,
  ⟨254, 3, 3166018, 3480227, 19959171775, 17285084095⟩]

private theorem hst_14_11 : statsWU 265 74 31 = (322432, 48513696, 15331184, 8748131744) := by decide +kernel
private theorem hpr_14_11 : checkProfile yB_lit yT_lit pB_14 pT_14 11 8 3 row_14_11 = true :=
  checkProfile_of_stats yStats_276 hst_14_11 (by decide +kernel)

private def row_14_12 : List AQInterval := [
  ⟨241, 4, 1507044, 1942032, 0, 0⟩,
  ⟨246, 4, 1942033, 2065235, 0, 0⟩,
  ⟨238, 3, 2065236, 2458396, 298807161585, 295988070831⟩,
  ⟨246, 3, 2458397, 2956191, 217639151439, 214820060685⟩,
  ⟨251, 3, 2956192, 3343679, 65015171775, 62322954687⟩,
  ⟨258, 3, 3343680, 3480227, 0, 0⟩]

private theorem hst_14_12 : statsWU 264 74 31 = (321024, 48140576, 15262720, 8649254944) := by decide +kernel
private theorem hpr_14_12 : checkProfile yB_lit yT_lit pB_14 pT_14 12 8 3 row_14_12 = true :=
  checkProfile_of_stats yStats_276 hst_14_12 (by decide +kernel)

private def row_14_13 : List AQInterval := [
  ⟨244, 4, 1634825, 2017705, 0, 0⟩,
  ⟨247, 4, 2017706, 2077724, 0, 0⟩,
  ⟨234, 3, 2077725, 2218825, 281991182001, 279244576689⟩,
  ⟨242, 3, 2218826, 2712178, 258087156506, 255268101161⟩,
  ⟨247, 3, 2712179, 3111522, 105887176884, 103194959796⟩,
  ⟨254, 3, 3111523, 3480227, 19959171775, 17285084095⟩]

private theorem hst_14_13 : statsWU 263 74 31 = (319616, 47768864, 15194256, 8551122976) := by decide +kernel
private theorem hpr_14_13 : checkProfile yB_lit yT_lit pB_14 pT_14 13 8 3 row_14_13 = true :=
  checkProfile_of_stats yStats_276 hst_14_13 (by decide +kernel)

private def row_14_14 : List AQInterval := [
  ⟨248, 4, 1762606, 2084106, 0, 0⟩,
  ⟨234, 3, 2084107, 2212317, 281983182001, 279236579908⟩,
  ⟨242, 3, 2212318, 2708318, 257951156506, 255132155884⟩,
  ⟨247, 3, 2708319, 3107975, 105887176884, 103194959796⟩,
  ⟨253, 3, 3107976, 3468064, 15775176884, 13119218612⟩,
  ⟨260, 3, 3468065, 3480227, 0, 0⟩]

private theorem hst_14_14 : statsWU 262 74 31 = (318208, 47398560, 15125792, 8453733024) := by decide +kernel
private theorem hpr_14_14 : checkProfile yB_lit yT_lit pB_14 pT_14 14 8 3 row_14_14 = true :=
  checkProfile_of_stats yStats_276 hst_14_14 (by decide +kernel)

private def row_14_15 : List AQInterval := [
  ⟨251, 4, 1890387, 2082638, 0, 0⟩,
  ⟨234, 3, 2082639, 2205898, 281959182001, 279212589565⟩,
  ⟨245, 3, 2205899, 2824011, 270599141345, 267726248225⟩,
  ⟨249, 3, 2824012, 3197038, 114319166675, 111590693990⟩,
  ⟨255, 3, 3197039, 3480227, 24215166675, 21522949587⟩]

private theorem hst_14_15 : statsWU 261 74 31 = (316800, 47029664, 15057328, 8357082272) := by decide +kernel
private theorem hpr_14_15 : checkProfile yB_lit yT_lit pB_14 pT_14 15 8 3 row_14_15 = true :=
  checkProfile_of_stats yStats_276 hst_14_15 (by decide +kernel)

private def row_14_16 : List AQInterval := [
  ⟨253, 4, 2018168, 2095275, 0, 0⟩,
  ⟨234, 3, 2095276, 2198230, 281911182001, 279164608879⟩,
  ⟨234, 3, 2198231, 2216083, 224879197390, 222205109710⟩,
  ⟨236, 3, 2216084, 2375769, 232863187125, 230152843848⟩,
  ⟨248, 3, 2375770, 3016680, 225543141345, 222688377633⟩,
  ⟨252, 3, 3016681, 3373657, 69263166675, 66552823398⟩,
  ⟨258, 3, 3373658, 3480227, 0, 0⟩]

private theorem hst_14_16 : statsWU 260 74 31 = (315392, 46662176, 14988864, 8261167904) := by decide +kernel
private theorem hpr_14_16 : checkProfile yB_lit yT_lit pB_14 pT_14 16 8 3 row_14_16 = true :=
  checkProfile_of_stats yStats_276 hst_14_16 (by decide +kernel)

private def row_14_17 : List AQInterval := [
  ⟨248, 3, 2145949, 2732542, 337127111455, 334131233221⟩,
  ⟨247, 3, 2732543, 3097583, 105879176884, 103186963015⟩,
  ⟨253, 3, 3097584, 3458306, 15775176884, 13119218612⟩,
  ⟨260, 3, 3458307, 3480227, 0, 0⟩]

private theorem hst_14_17 : statsWU 259 74 31 = (313984, 46296096, 14920400, 8165987104) := by decide +kernel
private theorem hpr_14_17 : checkProfile yB_lit yT_lit pB_14 pT_14 17 8 3 row_14_17 = true :=
  checkProfile_of_stats yStats_276 hst_14_17 (by decide +kernel)

private def row_14_18 : List AQInterval := [
  ⟨248, 3, 2273730, 2906834, 280455126319, 277529898697⟩,
  ⟨250, 3, 2906835, 3278303, 60823176884, 58149092423⟩,
  ⟨256, 3, 3278304, 3480227, 0, 0⟩]

private theorem hst_14_18 : statsWU 258 74 31 = (312576, 45931424, 14851936, 8071537056) := by decide +kernel
private theorem hpr_14_18 : checkProfile yB_lit yT_lit pB_14 pT_14 18 8 3 row_14_18 = true :=
  checkProfile_of_stats yStats_276 hst_14_18 (by decide +kernel)

private def row_14_19 : List AQInterval := [
  ⟨250, 3, 2401511, 3070870, 231479131311, 228589679655⟩,
  ⟨253, 3, 3070871, 3451813, 15767176884, 13111221831⟩,
  ⟨260, 3, 3451814, 3480227, 0, 0⟩]

private theorem hst_14_19 : statsWU 257 74 31 = (311168, 45568160, 14783472, 7977814944) := by decide +kernel
private theorem hpr_14_19 : checkProfile yB_lit yT_lit pB_14 pT_14 19 8 3 row_14_19 = true :=
  checkProfile_of_stats yStats_276 hst_14_19 (by decide +kernel)

private def row_14_20 : List AQInterval := [
  ⟨247, 3, 2529292, 3037447, 162615161585, 159850871087⟩,
  ⟨252, 3, 3037448, 3360529, 68967166675, 66256942501⟩,
  ⟨258, 3, 3360530, 3480227, 0, 0⟩]

private theorem hst_14_20 : statsWU 256 74 31 = (309760, 45206304, 14715008, 7884817952) := by decide +kernel
private theorem hpr_14_20 : checkProfile yB_lit yT_lit pB_14 pT_14 20 8 3 row_14_20 = true :=
  checkProfile_of_stats yStats_276 hst_14_20 (by decide +kernel)

private def row_14_21 : List AQInterval := [
  ⟨249, 3, 2657073, 3117211, 169943151439, 167143252363⟩,
  ⟨254, 3, 3117212, 3480227, 19791171775, 17117151694⟩]

private theorem hst_14_21 : statsWU 255 74 31 = (308352, 44845856, 14646544, 7792543264) := by decide +kernel
private theorem hpr_14_21 : checkProfile yB_lit yT_lit pB_14 pT_14 21 8 3 row_14_21 = true :=
  checkProfile_of_stats yStats_276 hst_14_21 (by decide +kernel)

private def row_14_22 : List AQInterval := [
  ⟨251, 3, 2784854, 3258084, 121015156506, 118251255507⟩,
  ⟨256, 3, 3258085, 3480227, 0, 0⟩]

private theorem hst_14_22 : statsWU 254 74 31 = (306944, 44486816, 14578080, 7700988064) := by decide +kernel
private theorem hpr_14_22 : checkProfile yB_lit yT_lit pB_14 pT_14 22 8 3 row_14_22 = true :=
  checkProfile_of_stats yStats_276 hst_14_22 (by decide +kernel)

private def row_14_23 : List AQInterval := [
  ⟨253, 3, 2912635, 3392870, 72071161585, 69343303729⟩,
  ⟨259, 3, 3392871, 3480227, 0, 0⟩]

private theorem hst_14_23 : statsWU 253 74 31 = (305536, 44129184, 14509616, 7610149536) := by decide +kernel
private theorem hpr_14_23 : checkProfile yB_lit yT_lit pB_14 pT_14 23 8 3 row_14_23 = true :=
  checkProfile_of_stats yStats_276 hst_14_23 (by decide +kernel)

private def row_14_24 : List AQInterval := [
  ⟨256, 3, 3040416, 3480227, 82783146385, 80002049488⟩]

private theorem hst_14_24 : statsWU 252 74 31 = (304128, 43772960, 14441152, 7520024864) := by decide +kernel
private theorem hpr_14_24 : checkProfile yB_lit yT_lit pB_14 pT_14 24 8 3 row_14_24 = true :=
  checkProfile_of_stats yStats_276 hst_14_24 (by decide +kernel)

private def row_14_25 : List AQInterval := [
  ⟨258, 3, 3168197, 3480227, 34007151439, 31261949611⟩]

private theorem hst_14_25 : statsWU 251 74 31 = (302720, 43418144, 14372688, 7430611232) := by decide +kernel
private theorem hpr_14_25 : checkProfile yB_lit yT_lit pB_14 pT_14 25 8 3 row_14_25 = true :=
  checkProfile_of_stats yStats_276 hst_14_25 (by decide +kernel)

private def group14 : List (ℕ × List AQInterval) := [(5, row_14_5), (6, row_14_6), (7, row_14_7), (8, row_14_8), (9, row_14_9), (10, row_14_10), (11, row_14_11), (12, row_14_12), (13, row_14_13), (14, row_14_14), (15, row_14_15), (16, row_14_16), (17, row_14_17), (18, row_14_18), (19, row_14_19), (20, row_14_20), (21, row_14_21), (22, row_14_22), (23, row_14_23), (24, row_14_24), (25, row_14_25)]

theorem group14_ok : checkGroup 8 3 group14 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_14
  unfold group14
  refine checkGroup_go_cons rfl hpr_14_5 ?_
  refine checkGroup_go_cons rfl hpr_14_6 ?_
  refine checkGroup_go_cons rfl hpr_14_7 ?_
  refine checkGroup_go_cons rfl hpr_14_8 ?_
  refine checkGroup_go_cons rfl hpr_14_9 ?_
  refine checkGroup_go_cons rfl hpr_14_10 ?_
  refine checkGroup_go_cons rfl hpr_14_11 ?_
  refine checkGroup_go_cons rfl hpr_14_12 ?_
  refine checkGroup_go_cons rfl hpr_14_13 ?_
  refine checkGroup_go_cons rfl hpr_14_14 ?_
  refine checkGroup_go_cons rfl hpr_14_15 ?_
  refine checkGroup_go_cons rfl hpr_14_16 ?_
  refine checkGroup_go_cons rfl hpr_14_17 ?_
  refine checkGroup_go_cons rfl hpr_14_18 ?_
  refine checkGroup_go_cons rfl hpr_14_19 ?_
  refine checkGroup_go_cons rfl hpr_14_20 ?_
  refine checkGroup_go_cons rfl hpr_14_21 ?_
  refine checkGroup_go_cons rfl hpr_14_22 ?_
  refine checkGroup_go_cons rfl hpr_14_23 ?_
  refine checkGroup_go_cons rfl hpr_14_24 ?_
  refine checkGroup_go_cons rfl hpr_14_25 ?_
  exact checkGroup_go_nil

theorem groupChecks7004 : GroupChecks := by
  intro r h hhLo hhHi hrLo hrHi
  have casesRH : (r = 2 ∧ h = 1) ∨
      (r = 3 ∧ h = 1) ∨
      (r = 4 ∧ h = 1) ∨
      (r = 4 ∧ h = 2) ∨
      (r = 5 ∧ h = 1) ∨
      (r = 5 ∧ h = 2) ∨
      (r = 6 ∧ h = 1) ∨
      (r = 6 ∧ h = 2) ∨
      (r = 6 ∧ h = 3) ∨
      (r = 7 ∧ h = 1) ∨
      (r = 7 ∧ h = 2) ∨
      (r = 7 ∧ h = 3) ∨
      (r = 8 ∧ h = 1) ∨
      (r = 8 ∧ h = 2) ∨
      (r = 8 ∧ h = 3) := by omega
  rcases casesRH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, group0_ok⟩
  · exact ⟨_, group1_ok⟩
  · exact ⟨_, group2_ok⟩
  · exact ⟨_, group3_ok⟩
  · exact ⟨_, group4_ok⟩
  · exact ⟨_, group5_ok⟩
  · exact ⟨_, group6_ok⟩
  · exact ⟨_, group7_ok⟩
  · exact ⟨_, group8_ok⟩
  · exact ⟨_, group9_ok⟩
  · exact ⟨_, group10_ok⟩
  · exact ⟨_, group11_ok⟩
  · exact ⟨_, group12_ok⟩
  · exact ⟨_, group13_ok⟩
  · exact ⟨_, group14_ok⟩

end Koala7000.Anchor25QCert
