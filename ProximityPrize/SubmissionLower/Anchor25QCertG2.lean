import ProximityPrize.SubmissionLower.Anchor25QCertG1

-- Quotient interpolation for agreement 179400, based on RKursatV's 70.03 checker.
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

private def pB_8 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1471)) (.node (.leaf 2972) (.leaf 4516))) (.node (.node (.leaf 7514) (.leaf 10582)) (.node (.leaf 13721) (.leaf 18306)))) (.node (.node (.node (.leaf 22987) (.leaf 27775)) (.node (.leaf 33988) (.leaf 40330))) (.node (.node (.leaf 46803) (.leaf 54686)) (.node (.leaf 62720) (.leaf 70914))))) (.node (.node (.node (.node (.leaf 80493) (.leaf 90249)) (.node (.leaf 100185) (.leaf 111484))) (.node (.node (.leaf 122978) (.leaf 134674)) (.node (.leaf 147704) (.leaf 160948)))) (.node (.node (.node (.leaf 174410) (.leaf 189177)) (.node (.leaf 204172) (.leaf 219400))) (.node (.node (.leaf 235900) (.leaf 252640)) (.node (.leaf 269625) (.leaf 287846)))))) (.node (.node (.node (.node (.node (.leaf 306316) (.leaf 325041)) (.node (.leaf 344964) (.leaf 365145))) (.node (.node (.leaf 385589) (.leaf 407194)) (.node (.leaf 429063) (.leaf 451205)))) (.node (.node (.node (.leaf 474467) (.leaf 498002)) (.node (.leaf 521815) (.leaf 546711))) (.node (.node (.leaf 571883) (.leaf 597343)) (.node (.leaf 623842) (.leaf 650626))))) (.node (.node (.node (.node (.leaf 677700) (.leaf 705776)) (.node (.leaf 734137) (.leaf 762798))) (.node (.node (.leaf 792414) (.leaf 822324)) (.node (.leaf 852533) (.leaf 883660)))) (.node (.node (.node (.leaf 915078) (.leaf 946805)) (.node (.leaf 979400) (.leaf 1012295))) (.node (.node (.leaf 1045495) (.leaf 1079526)) (.node (.leaf 1113852) (.leaf 1148493))))))) (.node (.node (.node (.node (.node (.node (.leaf 1183914) (.leaf 1219639)) (.node (.leaf 1255675) (.leaf 1292454))) (.node (.node (.leaf 1329532) (.leaf 1366931)) (.node (.leaf 1405022) (.leaf 1443421)))) (.node (.node (.node (.leaf 1482137) (.leaf 1521508)) (.node (.leaf 1561182) (.leaf 1601183))) (.node (.node (.leaf 1641788) (.leaf 1682705)) (.node (.leaf 1723945) (.leaf 1765752))))) (.node (.node (.node (.node (.leaf 1807866) (.leaf 1850313)) (.node (.leaf 1893276) (.leaf 1936555))) (.node (.node (.leaf 1980163) (.leaf 2024250)) (.node (.leaf 2068648) (.leaf 2113385)))) (.node (.node (.node (.leaf 2158550) (.leaf 2204035)) (.node (.leaf 2249855) (.leaf 2296066))) (.node (.node (.leaf 2342592) (.leaf 2389463)) (.node (.leaf 2436674) (.leaf 2484209)))))) (.node (.node (.node (.node (.node (.leaf 2532085) (.leaf 2580264)) (.node (.leaf 2628763) (.leaf 2677567))) (.node (.node (.leaf 2726670) (.leaf 2776057)) (.node (.leaf 2825746) (.leaf 2875698)))) (.node (.node (.node (.leaf 2925931) (.leaf 2976431)) (.node (.leaf 3027191) (.leaf 3078197))) (.node (.node (.leaf 3129468) (.leaf 3180964)) (.node (.leaf 3232704) (.leaf 3284675))))) (.node (.node (.node (.node (.leaf 3336869) (.leaf 3389273)) (.node (.leaf 3441907) (.leaf 3494730))) (.node (.node (.leaf 3547762) (.leaf 3600991)) (.node (.leaf 3654408) (.leaf 3708001)))) (.node (.node (.node (.leaf 3761791) (.leaf 3815736)) (.node (.leaf 3869857) (.leaf 3924143))) (.node (.node (.leaf 3978584) (.leaf 4033170)) (.node (.leaf 4087891) (.leaf 4142738)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4197702) (.leaf 4252774)) (.node (.leaf 4307946) (.leaf 4363210))) (.node (.node (.leaf 4418558) (.leaf 4473983)) (.node (.leaf 4529478) (.leaf 4585036)))) (.node (.node (.node (.leaf 4640651) (.leaf 4696317)) (.node (.leaf 4752028) (.leaf 4807779))) (.node (.node (.leaf 4863565) (.leaf 4919381)) (.node (.leaf 4975223) (.leaf 5031087))))) (.node (.node (.node (.node (.leaf 5086969) (.leaf 5142866)) (.node (.leaf 5198775) (.leaf 5254693))) (.node (.node (.leaf 5310618) (.leaf 5366548)) (.node (.leaf 5422481) (.leaf 5478416)))) (.node (.node (.node (.leaf 5534352) (.leaf 5590288)) (.node (.leaf 5646224) (.leaf 5702160))) (.node (.node (.leaf 5758096) (.leaf 5814032)) (.node (.leaf 5869968) (.leaf 5925904)))))) (.node (.node (.node (.node (.node (.leaf 5981840) (.leaf 6037776)) (.node (.leaf 6093712) (.leaf 6149648))) (.node (.node (.leaf 6205584) (.leaf 6261520)) (.node (.leaf 6317456) (.leaf 6373392)))) (.node (.node (.node (.leaf 6429328) (.leaf 6485264)) (.node (.leaf 6541200) (.leaf 6597136))) (.node (.node (.leaf 6653072) (.leaf 6709008)) (.node (.leaf 6764944) (.leaf 6820880))))) (.node (.node (.node (.node (.leaf 6876816) (.leaf 6932752)) (.node (.leaf 6988688) (.leaf 7044624))) (.node (.node (.leaf 7100560) (.leaf 7156496)) (.node (.leaf 7212432) (.leaf 7268368)))) (.node (.node (.node (.leaf 7324304) (.leaf 7380240)) (.node (.leaf 7436176) (.leaf 7492112))) (.node (.node (.leaf 7548048) (.leaf 7603984)) (.node (.leaf 7659920) (.leaf 7715856))))))) (.node (.node (.node (.node (.node (.node (.leaf 7771792) (.leaf 7827728)) (.node (.leaf 7883664) (.leaf 7939600))) (.node (.node (.leaf 7995536) (.leaf 8051472)) (.node (.leaf 8107408) (.leaf 8163344)))) (.node (.node (.node (.leaf 8219280) (.leaf 8275216)) (.node (.leaf 8331152) (.leaf 8387088))) (.node (.node (.leaf 8443024) (.leaf 8498960)) (.node (.leaf 8554896) (.leaf 8610832))))) (.node (.node (.node (.node (.leaf 8666768) (.leaf 8722704)) (.node (.leaf 8778640) (.leaf 8834576))) (.node (.node (.leaf 8890512) (.leaf 8946448)) (.node (.leaf 9002384) (.leaf 9058320)))) (.node (.node (.node (.leaf 9114256) (.leaf 9170192)) (.node (.leaf 9226128) (.leaf 9282064))) (.node (.node (.leaf 9338000) (.leaf 9393936)) (.node (.leaf 9449872) (.leaf 9505808)))))) (.node (.node (.node (.node (.node (.leaf 9561744) (.leaf 9617680)) (.node (.leaf 9673616) (.leaf 9729552))) (.node (.node (.leaf 9785488) (.leaf 9841424)) (.node (.leaf 9897360) (.leaf 9953296)))) (.node (.node (.node (.leaf 10009232) (.leaf 10065168)) (.node (.leaf 10121104) (.leaf 10177040))) (.node (.node (.leaf 10232976) (.leaf 10288912)) (.node (.leaf 10344848) (.leaf 10400784))))) (.node (.node (.node (.node (.leaf 10456720) (.leaf 10512656)) (.node (.leaf 10568592) (.leaf 10624528))) (.node (.node (.leaf 10680464) (.leaf 10736400)) (.node (.leaf 10792336) (.leaf 10848272)))) (.node (.node (.node (.leaf 10904208) (.leaf 10960144)) (.node (.leaf 11016080) (.leaf 11072016))) (.node (.node (.leaf 11127952) (.leaf 11183888)) (.node (.leaf 11239824) (.leaf 11295760))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11351696) (.leaf 11407632)) (.node (.leaf 11463568) (.leaf 11519504))) (.node (.node (.leaf 11575440) (.leaf 11631376)) (.node (.leaf 11687312) (.leaf 11743248)))) (.node (.node (.node (.leaf 11799184) (.leaf 11855120)) (.node (.leaf 11911056) (.leaf 11966992))) (.node (.node (.leaf 12022928) (.leaf 12078864)) (.node (.leaf 12134800) (.leaf 12190736))))) (.node (.node (.node (.node (.leaf 12246672) (.leaf 12302608)) (.node (.leaf 12358544) (.leaf 12414480))) (.node (.node (.leaf 12470416) (.leaf 12526352)) (.node (.leaf 12582288) (.leaf 12638224)))) (.node (.node (.node (.leaf 12694160) (.leaf 12750096)) (.node (.leaf 12806032) (.leaf 12861968))) (.node (.node (.leaf 12917904) (.leaf 12973840)) (.node (.leaf 13029776) (.leaf 13085712)))))) (.node (.node (.node (.node (.node (.leaf 13141648) (.leaf 13197584)) (.node (.leaf 13253520) (.leaf 13309456))) (.node (.node (.leaf 13365392) (.leaf 13421328)) (.node (.leaf 13477264) (.leaf 13533200)))) (.node (.node (.node (.leaf 13589136) (.leaf 13645072)) (.node (.leaf 13701008) (.leaf 13756944))) (.node (.node (.leaf 13812880) (.leaf 13868816)) (.node (.leaf 13924752) (.leaf 13980688))))) (.node (.node (.node (.node (.leaf 14036624) (.leaf 14092560)) (.node (.leaf 14148496) (.leaf 14204432))) (.node (.node (.leaf 14260368) (.leaf 14316304)) (.node (.leaf 14372240) (.leaf 14428176)))) (.node (.node (.node (.leaf 14484112) (.leaf 14540048)) (.node (.leaf 14595984) (.leaf 14651920))) (.node (.node (.leaf 14707856) (.leaf 14763792)) (.node (.leaf 14819728) (.leaf 14875664))))))) (.node (.node (.node (.node (.node (.node (.leaf 14931600) (.leaf 14987536)) (.node (.leaf 15043472) (.leaf 15099408))) (.node (.node (.leaf 15155344) (.leaf 15211280)) (.node (.leaf 15267216) (.leaf 15323152)))) (.node (.node (.node (.leaf 15379088) (.leaf 15435024)) (.node (.leaf 15490960) (.leaf 15546896))) (.node (.node (.leaf 15602832) (.leaf 15658768)) (.node (.leaf 15714704) (.leaf 15770640))))) (.node (.node (.node (.node (.leaf 15826576) (.leaf 15882512)) (.node (.leaf 15938448) (.leaf 15994384))) (.node (.node (.leaf 16050320) (.leaf 16106256)) (.node (.leaf 16162192) (.leaf 16218128)))) (.node (.node (.node (.leaf 16274064) (.leaf 16330000)) (.node (.leaf 16385936) (.leaf 16441872))) (.node (.node (.leaf 16497808) (.leaf 16553744)) (.node (.leaf 16609680) (.leaf 16665616)))))) (.node (.node (.node (.node (.node (.leaf 16721552) (.leaf 16777488)) (.node (.leaf 16833424) (.leaf 16889360))) (.node (.node (.leaf 16945296) (.leaf 17001232)) (.node (.leaf 17057168) (.leaf 17113104)))) (.node (.node (.node (.leaf 17169040) (.leaf 17224976)) (.node (.leaf 17280912) (.leaf 17336848))) (.node (.node (.leaf 17392784) (.leaf 17448720)) (.node (.leaf 17504656) (.leaf 17560592))))) (.node (.node (.node (.node (.leaf 17616528) (.leaf 17672464)) (.node (.leaf 17728400) (.leaf 17784336))) (.node (.node (.leaf 17840272) (.leaf 17896208)) (.node (.leaf 17952144) (.leaf 18008080)))) (.node (.node (.node (.leaf 18064016) (.leaf 18119952)) (.node (.leaf 18175888) (.leaf 18231824))) (.node (.node (.leaf 18287760) (.leaf 18343696)) (.node (.leaf 18399632) (.leaf 18455568)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18511504) (.leaf 18567440)) (.node (.leaf 18623376) (.leaf 18679312))) (.node (.node (.leaf 18735248) (.leaf 18791184)) (.node (.leaf 18847120) (.leaf 18903056)))) (.node (.node (.node (.leaf 18958992) (.leaf 19014928)) (.node (.leaf 19070864) (.leaf 19126800))) (.node (.node (.leaf 19182736) (.leaf 19238672)) (.node (.leaf 19294608) (.leaf 19350544))))) (.node (.node (.node (.node (.leaf 19406480) (.leaf 19462416)) (.node (.leaf 19518352) (.leaf 19574288))) (.node (.node (.leaf 19630224) (.leaf 19686160)) (.node (.leaf 19742096) (.leaf 19798032)))) (.node (.node (.node (.leaf 19853968) (.leaf 19909904)) (.node (.leaf 19965840) (.leaf 20021776))) (.node (.node (.leaf 20077712) (.leaf 20133648)) (.node (.leaf 20189584) (.leaf 20245520)))))) (.node (.node (.node (.node (.node (.leaf 20301456) (.leaf 20357392)) (.node (.leaf 20413328) (.leaf 20469264))) (.node (.node (.leaf 20525200) (.leaf 20581136)) (.node (.leaf 20637072) (.leaf 20693008)))) (.node (.node (.node (.leaf 20748944) (.leaf 20804880)) (.node (.leaf 20860816) (.leaf 20916752))) (.node (.node (.leaf 20972688) (.leaf 21028624)) (.node (.leaf 21084560) (.leaf 21140496))))) (.node (.node (.node (.node (.leaf 21196432) (.leaf 21252368)) (.node (.leaf 21308304) (.leaf 21364240))) (.node (.node (.leaf 21420176) (.leaf 21476112)) (.node (.leaf 21532048) (.leaf 21587984)))) (.node (.node (.node (.leaf 21643920) (.leaf 21699856)) (.node (.leaf 21755792) (.leaf 21811728))) (.node (.node (.leaf 21867664) (.leaf 21923600)) (.node (.leaf 21979536) (.leaf 22035472))))))) (.node (.node (.node (.node (.node (.node (.leaf 22091408) (.leaf 22147344)) (.node (.leaf 22203280) (.leaf 22259216))) (.node (.node (.leaf 22315152) (.leaf 22371088)) (.node (.leaf 22427024) (.leaf 22482960)))) (.node (.node (.node (.leaf 22538896) (.leaf 22594832)) (.node (.leaf 22650768) (.leaf 22706704))) (.node (.node (.leaf 22762640) (.leaf 22818576)) (.node (.leaf 22874512) (.leaf 22930448))))) (.node (.node (.node (.node (.leaf 22986384) (.leaf 23042320)) (.node (.leaf 23098256) (.leaf 23154192))) (.node (.node (.leaf 23210128) (.leaf 23266064)) (.node (.leaf 23322000) (.leaf 23377936)))) (.node (.node (.node (.leaf 23433872) (.leaf 23489808)) (.node (.leaf 23545744) (.leaf 23601680))) (.node (.node (.leaf 23657616) (.leaf 23713552)) (.node (.leaf 23769488) (.leaf 23825424)))))) (.node (.node (.node (.node (.node (.leaf 23881360) (.leaf 23937296)) (.node (.leaf 23993232) (.leaf 24049168))) (.node (.node (.leaf 24105104) (.leaf 24161040)) (.node (.leaf 24216976) (.leaf 24272912)))) (.node (.node (.node (.leaf 24328848) (.leaf 24384784)) (.node (.leaf 24440720) (.leaf 24496656))) (.node (.node (.leaf 24552592) (.leaf 24608528)) (.node (.leaf 24664464) (.leaf 24720400))))) (.node (.node (.node (.node (.leaf 24776336) (.leaf 24832272)) (.node (.leaf 24888208) (.leaf 24944144))) (.node (.node (.leaf 25000080) (.leaf 25056016)) (.node (.leaf 25111952) (.leaf 25167888)))) (.node (.node (.node (.leaf 25223824) (.leaf 25279760)) (.node (.leaf 25335696) (.leaf 25391632))) (.node (.node (.leaf 25447568) (.leaf 25503504)) (.node (.leaf 25559440) (.leaf 25615376))))))))))
private def pT_8 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21944)) (.node (.leaf 24528) (.leaf 27331))) (.node (.node (.leaf 30365) (.leaf 33640)) (.node (.leaf 37169) (.leaf 40961)))) (.node (.node (.node (.leaf 45030) (.leaf 49385)) (.node (.leaf 54040) (.leaf 59004))) (.node (.node (.leaf 64292) (.leaf 69912)) (.node (.leaf 75880) (.leaf 82204))))) (.node (.node (.node (.node (.leaf 88900) (.leaf 95976)) (.node (.leaf 103449) (.leaf 111326))) (.node (.node (.leaf 119625) (.leaf 128353)) (.node (.leaf 137528) (.leaf 147157)))) (.node (.node (.node (.leaf 157259) (.leaf 167840)) (.node (.leaf 178920) (.leaf 190505))) (.node (.node (.leaf 202615) (.leaf 215256)) (.node (.leaf 228448) (.leaf 242197))))))) (.node (.node (.node (.node (.node (.node (.leaf 256523) (.leaf 271432)) (.node (.leaf 286944) (.leaf 303065))) (.node (.node (.leaf 319815) (.leaf 337200)) (.node (.leaf 355240) (.leaf 373941)))) (.node (.node (.node (.leaf 393323) (.leaf 413392)) (.node (.leaf 434168) (.leaf 455657))) (.node (.node (.leaf 477879) (.leaf 500840)) (.node (.leaf 524560) (.leaf 549045))))) (.node (.node (.node (.node (.leaf 574315) (.leaf 600376)) (.node (.leaf 627248) (.leaf 654937))) (.node (.node (.leaf 683463) (.leaf 712832)) (.node (.leaf 743064) (.leaf 774165)))) (.node (.node (.node (.leaf 806155) (.leaf 839040)) (.node (.leaf 872840) (.leaf 907561))) (.node (.node (.leaf 943223) (.leaf 979832)) (.node (.leaf 1017408) (.leaf 1055957)))))) (.node (.node (.node (.node (.node (.leaf 1095499) (.leaf 1136040)) (.node (.leaf 1177599) (.leaf 1220183))) (.node (.node (.leaf 1263810) (.leaf 1308487)) (.node (.leaf 1354232) (.leaf 1401052)))) (.node (.node (.node (.leaf 1448964) (.leaf 1497976)) (.node (.leaf 1548104) (.leaf 1599356))) (.node (.node (.leaf 1651748) (.leaf 1705288)) (.node (.leaf 1759991) (.leaf 1815866))))) (.node (.node (.node (.node (.leaf 1872927) (.leaf 1931183)) (.node (.leaf 1990648) (.leaf 2051331))) (.node (.node (.leaf 2113245) (.leaf 2176400)) (.node (.leaf 2240808) (.leaf 2306479)))) (.node (.node (.node (.leaf 2373425) (.leaf 2441656)) (.node (.leaf 2511183) (.leaf 2582017))) (.node (.node (.leaf 2654168) (.leaf 2727646)) (.node (.leaf 2802461) (.leaf 2878622)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2956138) (.leaf 3035018)) (.node (.leaf 3115270) (.leaf 3196902))) (.node (.node (.leaf 3279922) (.leaf 3364337)) (.node (.leaf 3450154) (.leaf 3537380)))) (.node (.node (.node (.leaf 3626021) (.leaf 3716083)) (.node (.leaf 3807572) (.leaf 3900493))) (.node (.node (.leaf 3994851) (.leaf 4090651)) (.node (.leaf 4187897) (.leaf 4286593))))) (.node (.node (.node (.node (.leaf 4386743) (.leaf 4488350)) (.node (.leaf 4591417) (.leaf 4695947))) (.node (.node (.leaf 4801942) (.leaf 4909404)) (.node (.leaf 5018335) (.leaf 5128736)))) (.node (.node (.node (.leaf 5240608) (.leaf 5353952)) (.node (.leaf 5468768) (.leaf 5585056))) (.node (.node (.leaf 5702816) (.leaf 5822048)) (.node (.leaf 5942752) (.leaf 6064928)))))) (.node (.node (.node (.node (.node (.leaf 6188576) (.leaf 6313696)) (.node (.leaf 6440288) (.leaf 6568352))) (.node (.node (.leaf 6697888) (.leaf 6828896)) (.node (.leaf 6961376) (.leaf 7095328)))) (.node (.node (.node (.leaf 7230752) (.leaf 7367648)) (.node (.leaf 7506016) (.leaf 7645856))) (.node (.node (.leaf 7787168) (.leaf 7929952)) (.node (.leaf 8074208) (.leaf 8219936))))) (.node (.node (.node (.node (.leaf 8367136) (.leaf 8515808)) (.node (.leaf 8665952) (.leaf 8817568))) (.node (.node (.leaf 8970656) (.leaf 9125216)) (.node (.leaf 9281248) (.leaf 9438752)))) (.node (.node (.node (.leaf 9597728) (.leaf 9758176)) (.node (.leaf 9920096) (.leaf 10083488))) (.node (.node (.leaf 10248352) (.leaf 10414688)) (.node (.leaf 10582496) (.leaf 10751776))))))) (.node (.node (.node (.node (.node (.node (.leaf 10922528) (.leaf 11094752)) (.node (.leaf 11268448) (.leaf 11443616))) (.node (.node (.leaf 11620256) (.leaf 11798368)) (.node (.leaf 11977952) (.leaf 12159008)))) (.node (.node (.node (.leaf 12341536) (.leaf 12525536)) (.node (.leaf 12711008) (.leaf 12897952))) (.node (.node (.leaf 13086368) (.leaf 13276256)) (.node (.leaf 13467616) (.leaf 13660448))))) (.node (.node (.node (.node (.leaf 13854752) (.leaf 14050528)) (.node (.leaf 14247776) (.leaf 14446496))) (.node (.node (.leaf 14646688) (.leaf 14848352)) (.node (.leaf 15051488) (.leaf 15256096)))) (.node (.node (.node (.leaf 15462176) (.leaf 15669728)) (.node (.leaf 15878752) (.leaf 16089248))) (.node (.node (.leaf 16301216) (.leaf 16514656)) (.node (.leaf 16729568) (.leaf 16945952)))))) (.node (.node (.node (.node (.node (.leaf 17163808) (.leaf 17383136)) (.node (.leaf 17603936) (.leaf 17826208))) (.node (.node (.leaf 18049952) (.leaf 18275168)) (.node (.leaf 18501856) (.leaf 18730016)))) (.node (.node (.node (.leaf 18959648) (.leaf 19190752)) (.node (.leaf 19423328) (.leaf 19657376))) (.node (.node (.leaf 19892896) (.leaf 20129888)) (.node (.leaf 20368352) (.leaf 20608288))))) (.node (.node (.node (.node (.leaf 20849696) (.leaf 21092576)) (.node (.leaf 21336928) (.leaf 21582752))) (.node (.node (.leaf 21830048) (.leaf 22078816)) (.node (.leaf 22329056) (.leaf 22580768)))) (.node (.node (.node (.leaf 22833952) (.leaf 23088608)) (.node (.leaf 23344736) (.leaf 23602336))) (.node (.node (.leaf 23861408) (.leaf 24121952)) (.node (.leaf 24383968) (.leaf 24647456))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24912416) (.leaf 25178848)) (.node (.leaf 25446752) (.leaf 25716128))) (.node (.node (.leaf 25986976) (.leaf 26259296)) (.node (.leaf 26533088) (.leaf 26808352)))) (.node (.node (.node (.leaf 27085088) (.leaf 27363296)) (.node (.leaf 27642976) (.leaf 27924128))) (.node (.node (.leaf 28206752) (.leaf 28490848)) (.node (.leaf 28776416) (.leaf 29063456))))) (.node (.node (.node (.node (.leaf 29351968) (.leaf 29641952)) (.node (.leaf 29933408) (.leaf 30226336))) (.node (.node (.leaf 30520736) (.leaf 30816608)) (.node (.leaf 31113952) (.leaf 31412768)))) (.node (.node (.node (.leaf 31713056) (.leaf 32014816)) (.node (.leaf 32318048) (.leaf 32622752))) (.node (.node (.leaf 32928928) (.leaf 33236576)) (.node (.leaf 33545696) (.leaf 33856288)))))) (.node (.node (.node (.node (.node (.leaf 34168352) (.leaf 34481888)) (.node (.leaf 34796896) (.leaf 35113376))) (.node (.node (.leaf 35431328) (.leaf 35750752)) (.node (.leaf 36071648) (.leaf 36394016)))) (.node (.node (.node (.leaf 36717856) (.leaf 37043168)) (.node (.leaf 37369952) (.leaf 37698208))) (.node (.node (.leaf 38027936) (.leaf 38359136)) (.node (.leaf 38691808) (.leaf 39025952))))) (.node (.node (.node (.node (.leaf 39361568) (.leaf 39698656)) (.node (.leaf 40037216) (.leaf 40377248))) (.node (.node (.leaf 40718752) (.leaf 41061728)) (.node (.leaf 41406176) (.leaf 41752096)))) (.node (.node (.node (.leaf 42099488) (.leaf 42448352)) (.node (.leaf 42798688) (.leaf 43150496))) (.node (.node (.leaf 43503776) (.leaf 43858528)) (.node (.leaf 44214752) (.leaf 44572448))))))) (.node (.node (.node (.node (.node (.node (.leaf 44931616) (.leaf 45292256)) (.node (.leaf 45654368) (.leaf 46017952))) (.node (.node (.leaf 46383008) (.leaf 46749536)) (.node (.leaf 47117536) (.leaf 47487008)))) (.node (.node (.node (.leaf 47857952) (.leaf 48230368)) (.node (.leaf 48604256) (.leaf 48979616))) (.node (.node (.leaf 49356448) (.leaf 49734752)) (.node (.leaf 50114528) (.leaf 50495776))))) (.node (.node (.node (.node (.leaf 50878496) (.leaf 51262688)) (.node (.leaf 51648352) (.leaf 52035488))) (.node (.node (.leaf 52424096) (.leaf 52814176)) (.node (.leaf 53205728) (.leaf 53598752)))) (.node (.node (.node (.leaf 53993248) (.leaf 54389216)) (.node (.leaf 54786656) (.leaf 55185568))) (.node (.node (.leaf 55585952) (.leaf 55987808)) (.node (.leaf 56391136) (.leaf 56795936)))))) (.node (.node (.node (.node (.node (.leaf 57202208) (.leaf 57609952)) (.node (.leaf 58019168) (.leaf 58429856))) (.node (.node (.leaf 58842016) (.leaf 59255648)) (.node (.leaf 59670752) (.leaf 60087328)))) (.node (.node (.node (.leaf 60505376) (.leaf 60924896)) (.node (.leaf 61345888) (.leaf 61768352))) (.node (.node (.leaf 62192288) (.leaf 62617696)) (.node (.leaf 63044576) (.leaf 63472928))))) (.node (.node (.node (.node (.leaf 63902752) (.leaf 64334048)) (.node (.leaf 64766816) (.leaf 65201056))) (.node (.node (.leaf 65636768) (.leaf 66073952)) (.node (.leaf 66512608) (.leaf 66952736)))) (.node (.node (.node (.leaf 67394336) (.leaf 67837408)) (.node (.leaf 68281952) (.leaf 68727968))) (.node (.node (.leaf 69175456) (.leaf 69624416)) (.node (.leaf 70074848) (.leaf 70526752)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 70980128) (.leaf 71434976)) (.node (.leaf 71891296) (.leaf 72349088))) (.node (.node (.leaf 72808352) (.leaf 73269088)) (.node (.leaf 73731296) (.leaf 74194976)))) (.node (.node (.node (.leaf 74660128) (.leaf 75126752)) (.node (.leaf 75594848) (.leaf 76064416))) (.node (.node (.leaf 76535456) (.leaf 77007968)) (.node (.leaf 77481952) (.leaf 77957408))))) (.node (.node (.node (.node (.leaf 78434336) (.leaf 78912736)) (.node (.leaf 79392608) (.leaf 79873952))) (.node (.node (.leaf 80356768) (.leaf 80841056)) (.node (.leaf 81326816) (.leaf 81814048)))) (.node (.node (.node (.leaf 82302752) (.leaf 82792928)) (.node (.leaf 83284576) (.leaf 83777696))) (.node (.node (.leaf 84272288) (.leaf 84768352)) (.node (.leaf 85265888) (.leaf 85764896)))))) (.node (.node (.node (.node (.node (.leaf 86265376) (.leaf 86767328)) (.node (.leaf 87270752) (.leaf 87775648))) (.node (.node (.leaf 88282016) (.leaf 88789856)) (.node (.leaf 89299168) (.leaf 89809952)))) (.node (.node (.node (.leaf 90322208) (.leaf 90835936)) (.node (.leaf 91351136) (.leaf 91867808))) (.node (.node (.leaf 92385952) (.leaf 92905568)) (.node (.leaf 93426656) (.leaf 93949216))))) (.node (.node (.node (.node (.leaf 94473248) (.leaf 94998752)) (.node (.leaf 95525728) (.leaf 96054176))) (.node (.node (.leaf 96584096) (.leaf 97115488)) (.node (.leaf 97648352) (.leaf 98182688)))) (.node (.node (.node (.leaf 98718496) (.leaf 99255776)) (.node (.leaf 99794528) (.leaf 100334752))) (.node (.node (.leaf 100876448) (.leaf 101419616)) (.node (.leaf 101964256) (.leaf 102510368))))))) (.node (.node (.node (.node (.node (.node (.leaf 103057952) (.leaf 103607008)) (.node (.leaf 104157536) (.leaf 104709536))) (.node (.node (.leaf 105263008) (.leaf 105817952)) (.node (.leaf 106374368) (.leaf 106932256)))) (.node (.node (.node (.leaf 107491616) (.leaf 108052448)) (.node (.leaf 108614752) (.leaf 109178528))) (.node (.node (.leaf 109743776) (.leaf 110310496)) (.node (.leaf 110878688) (.leaf 111448352))))) (.node (.node (.node (.node (.leaf 112019488) (.leaf 112592096)) (.node (.leaf 113166176) (.leaf 113741728))) (.node (.node (.leaf 114318752) (.leaf 114897248)) (.node (.leaf 115477216) (.leaf 116058656)))) (.node (.node (.node (.leaf 116641568) (.leaf 117225952)) (.node (.leaf 117811808) (.leaf 118399136))) (.node (.node (.leaf 118987936) (.leaf 119578208)) (.node (.leaf 120169952) (.leaf 120763168)))))) (.node (.node (.node (.node (.node (.leaf 121357856) (.leaf 121954016)) (.node (.leaf 122551648) (.leaf 123150752))) (.node (.node (.leaf 123751328) (.leaf 124353376)) (.node (.leaf 124956896) (.leaf 125561888)))) (.node (.node (.node (.leaf 126168352) (.leaf 126776288)) (.node (.leaf 127385696) (.leaf 127996576))) (.node (.node (.leaf 128608928) (.leaf 129222752)) (.node (.leaf 129838048) (.leaf 130454816))))) (.node (.node (.node (.node (.leaf 131073056) (.leaf 131692768)) (.node (.leaf 132313952) (.leaf 132936608))) (.node (.node (.leaf 133560736) (.leaf 134186336)) (.node (.leaf 134813408) (.leaf 135441952)))) (.node (.node (.node (.leaf 136071968) (.leaf 136703456)) (.node (.leaf 137336416) (.leaf 137970848))) (.node (.node (.leaf 138606752) (.leaf 139244128)) (.node (.leaf 139882976) (.leaf 140523296))))))))))

private theorem hpT_8 : buildWUTables (W_BIG - 6) (U_BIG - 3) = (pB_8, pT_8) := by decide +kernel

private def row_8_3 : List AQInterval := [
  ⟨221, 6, 363597, 727848, 64702297851, 59197044948⟩,
  ⟨227, 6, 727849, 886185, 0, 0⟩,
  ⟨225, 5, 886186, 1025663, 229294611136, 224731594942⟩,
  ⟨230, 5, 1025664, 1219680, 158686611136, 154152005836⟩,
  ⟨236, 5, 1219681, 1433187, 90830602654, 86295997354⟩,
  ⟨238, 5, 1433188, 1520529, 12198628149, 7777730805⟩,
  ⟨243, 5, 1520530, 1668832, 0, 0⟩,
  ⟨234, 3, 1668833, 3480227, 0, 0⟩]

private theorem hst_8_3 : statsWU 273 76 31 = (347392, 53826992, 16912928, 9997923728) := by decide +kernel
private theorem hpr_8_3 : checkProfile yB_lit yT_lit pB_8 pT_8 3 6 3 row_8_3 = true :=
  checkProfile_of_stats yStats_276 hst_8_3 (by decide +kernel)

private def row_8_4 : List AQInterval := [
  ⟨225, 6, 491378, 814215, 67558257665, 61922496845⟩,
  ⟨229, 6, 814216, 926248, 0, 0⟩,
  ⟨228, 5, 926249, 1151491, 153502628149, 149024873608⟩,
  ⟨234, 5, 1151492, 1370897, 85390619635, 80912865094⟩,
  ⟨240, 5, 1370898, 1577376, 17398611136, 12920856595⟩,
  ⟨246, 5, 1577377, 1745905, 0, 0⟩,
  ⟨210, 1, 1745906, 3480227, 1420247725627, 1418793046651⟩]

private theorem hst_8_4 : statsWU 272 76 31 = (345920, 53425136, 16839632, 9888217040) := by decide +kernel
private theorem hpr_8_4 : checkProfile yB_lit yT_lit pB_8 pT_8 4 6 3 row_8_4 = true :=
  checkProfile_of_stats yStats_276 hst_8_4 (by decide +kernel)

private def row_8_5 : List AQInterval := [
  ⟨232, 6, 619159, 978947, 0, 0⟩,
  ⟨229, 5, 978948, 1182182, 155974619635, 151468463857⟩,
  ⟨235, 5, 1182183, 1398927, 87982611136, 83476455358⟩,
  ⟨241, 5, 1398928, 1603127, 20126602654, 15620446876⟩,
  ⟨243, 5, 1603128, 1663823, 0, 0⟩,
  ⟨239, 4, 1663824, 1940104, 260382899108, 256734355748⟩,
  ⟨212, 1, 1940105, 3480227, 1406623723924, 1405169044948⟩]

private theorem hst_8_5 : statsWU 271 76 31 = (344448, 53024752, 16766336, 9779312592) := by decide +kernel
private theorem hpr_8_5 : checkProfile yB_lit yT_lit pB_8 pT_8 5 6 3 row_8_5 = true :=
  checkProfile_of_stats yStats_276 hst_8_5 (by decide +kernel)

private def row_8_6 : List AQInterval := [
  ⟨238, 6, 746940, 1010884, 0, 0⟩,
  ⟨230, 5, 1010885, 1211814, 158406611136, 153872118501⟩,
  ⟨236, 5, 1211815, 1426029, 90550602654, 86016110019⟩,
  ⟨242, 5, 1426030, 1627980, 22838594190, 18304101555⟩,
  ⟨247, 5, 1627981, 1765144, 0, 0⟩,
  ⟨241, 4, 1765145, 1998240, 269342885509, 265646961688⟩,
  ⟨246, 4, 1998241, 2281612, 138278905925, 134701438085⟩,
  ⟨202, 0, 2281613, 3480227, 0, 0⟩]

private theorem hst_8_6 : statsWU 270 76 31 = (342976, 52625840, 16693040, 9671207440) := by decide +kernel
private theorem hpr_8_6 : checkProfile yB_lit yT_lit pB_8 pT_8 6 6 3 row_8_6 = true :=
  checkProfile_of_stats yStats_276 hst_8_6 (by decide +kernel)

private def row_8_7 : List AQInterval := [
  ⟨231, 5, 874721, 1193604, 243230560551, 238499103744⟩,
  ⟨235, 5, 1193605, 1394223, 87750611136, 83244548709⟩,
  ⟨241, 5, 1394224, 1598407, 19894602654, 15388540227⟩,
  ⟨247, 5, 1598408, 1762386, 0, 0⟩,
  ⟨240, 4, 1762387, 1945412, 264806892302, 261134660321⟩,
  ⟨245, 4, 1945413, 2189530, 210462885509, 206790653528⟩,
  ⟨247, 4, 2189531, 2333399, 66806926431, 63324225951⟩,
  ⟨228, 2, 2333400, 3480227, 0, 0⟩]

private theorem hst_8_7 : statsWU 269 76 31 = (341504, 52228400, 16619744, 9563898640) := by decide +kernel
private theorem hpr_8_7 : checkProfile yB_lit yT_lit pB_8 pT_8 7 6 3 row_8_7 = true :=
  checkProfile_of_stats yStats_276 hst_8_7 (by decide +kernel)

private def row_8_8 : List AQInterval := [
  ⟨234, 5, 1002502, 1324741, 167598577324, 162951545230⟩,
  ⟨239, 5, 1324742, 1538603, 14574619635, 10125359682⟩,
  ⟨245, 5, 1538604, 1709898, 0, 0⟩,
  ⟨250, 5, 1709899, 1826597, 0, 0⟩,
  ⟨240, 4, 1826598, 1974387, 188702919588, 185149143588⟩,
  ⟨245, 4, 1974388, 2223215, 134014912752, 130461136752⟩,
  ⟨251, 4, 2223216, 2491802, 83742899108, 80165431268⟩,
  ⟨256, 4, 2491803, 2705724, 29294892302, 25717424462⟩,
  ⟨247, 3, 2705725, 3480227, 0, 0⟩]

private theorem hst_8_8 : statsWU 268 76 31 = (340032, 51832432, 16546448, 9457383248) := by decide +kernel
private theorem hpr_8_8 : checkProfile yB_lit yT_lit pB_8 pT_8 8 6 3 row_8_8 = true :=
  checkProfile_of_stats yStats_276 hst_8_8 (by decide +kernel)

private def row_8_9 : List AQInterval := [
  ⟨238, 5, 1130283, 1474906, 94478585746, 89888085730⟩,
  ⟨243, 5, 1474907, 1654127, 0, 0⟩,
  ⟨248, 5, 1654128, 1780474, 0, 0⟩,
  ⟨241, 4, 1780475, 1977570, 269182885509, 265487026068⟩,
  ⟨245, 4, 1977571, 2219792, 134014912752, 130461136752⟩,
  ⟨251, 4, 2219793, 2488727, 83742899108, 80165431268⟩,
  ⟨253, 4, 2488728, 2593579, 16254912752, 12748520432⟩,
  ⟨258, 4, 2593580, 2784792, 0, 0⟩,
  ⟨235, 2, 2784793, 3480227, 0, 0⟩]

private theorem hst_8_9 : statsWU 267 76 31 = (338560, 51437936, 16473152, 9351658320) := by decide +kernel
private theorem hpr_8_9 : checkProfile yB_lit yT_lit pB_8 pT_8 9 6 3 row_8_9 = true :=
  checkProfile_of_stats yStats_276 hst_8_9 (by decide +kernel)

private def row_8_10 : List AQInterval := [
  ⟨242, 5, 1258064, 1618631, 21382594190, 16848687413⟩,
  ⟨247, 5, 1618632, 1754073, 0, 0⟩,
  ⟨241, 4, 1754074, 1973573, 269038885509, 265343084010⟩,
  ⟨245, 4, 1973574, 2216408, 134014912752, 130461136752⟩,
  ⟨251, 4, 2216409, 2485687, 83742899108, 80165431268⟩,
  ⟨257, 4, 2485688, 2733040, 33822885509, 30221729048⟩,
  ⟨244, 3, 2733041, 2978813, 344567192255, 341828415551⟩,
  ⟨218, 1, 2978814, 3480227, 0, 0⟩]

private theorem hst_8_10 : statsWU 266 76 31 = (337088, 51044912, 16399856, 9246720912) := by decide +kernel
private theorem hpr_8_10 : checkProfile yB_lit yT_lit pB_8 pT_8 10 6 3 row_8_10 = true :=
  checkProfile_of_stats yStats_276 hst_8_10 (by decide +kernel)

private def row_8_11 : List AQInterval := [
  ⟨245, 5, 1385845, 1691669, 27598568925, 22980832950⟩,
  ⟨249, 5, 1691670, 1795664, 0, 0⟩,
  ⟨241, 4, 1795665, 2009304, 192886912752, 189309448131⟩,
  ⟨246, 4, 2009305, 2254755, 138270905925, 134693441304⟩,
  ⟨252, 4, 2254756, 2518830, 88142892302, 84541745498⟩,
  ⟨258, 4, 2518831, 2778451, 0, 0⟩,
  ⟨260, 4, 2778452, 2847780, 0, 0⟩,
  ⟨264, 4, 2847781, 2976022, 0, 0⟩,
  ⟨251, 3, 2976023, 3403606, 322039171775, 319243534655⟩,
  ⟨203, 0, 3403607, 3480227, 0, 0⟩]

private theorem hst_8_11 : statsWU 265 76 31 = (335616, 50653360, 16326560, 9142568080) := by decide +kernel
private theorem hpr_8_11 : checkProfile yB_lit yT_lit pB_8 pT_8 11 6 3 row_8_11 = true :=
  checkProfile_of_stats yStats_276 hst_8_11 (by decide +kernel)

private def row_8_12 : List AQInterval := [
  ⟨240, 5, 1513626, 1560915, 0, 0⟩,
  ⟨241, 5, 1560916, 1590268, 0, 0⟩,
  ⟨242, 5, 1590269, 1618760, 0, 0⟩,
  ⟨243, 5, 1618761, 1646395, 0, 0⟩,
  ⟨238, 4, 1646396, 1832970, 255870905925, 252246122004⟩,
  ⟨242, 4, 1832971, 2050701, 197078905925, 193477778435⟩,
  ⟨247, 4, 2050702, 2291458, 142542899108, 138941771618⟩,
  ⟨253, 4, 2291459, 2550252, 92542885509, 88918101588⟩,
  ⟨258, 4, 2550253, 2775335, 0, 0⟩,
  ⟨264, 4, 2775336, 2972585, 0, 0⟩,
  ⟨251, 3, 2972586, 3348440, 322039171775, 319243534655⟩,
  ⟨202, 0, 3348441, 3480227, 0, 0⟩]

private theorem hst_8_12 : statsWU 264 76 31 = (334144, 50263280, 16253264, 9039196880) := by decide +kernel
private theorem hpr_8_12 : checkProfile yB_lit yT_lit pB_8 pT_8 12 6 3 row_8_12 = true :=
  checkProfile_of_stats yStats_276 hst_8_12 (by decide +kernel)

private def row_8_13 : List AQInterval := [
  ⟨247, 5, 1641407, 1744932, 0, 0⟩,
  ⟨240, 4, 1744933, 1919963, 264006892302, 260334982221⟩,
  ⟨244, 4, 1919964, 2130031, 205414892302, 201766558177⟩,
  ⟨249, 4, 2130032, 2363254, 151070885509, 147422551384⟩,
  ⟨254, 4, 2363255, 2619283, 20510905925, 16980824984⟩,
  ⟨260, 4, 2619284, 2841568, 0, 0⟩,
  ⟨265, 4, 2841569, 2998176, 0, 0⟩,
  ⟨251, 3, 2998177, 3297194, 322039171775, 319243534655⟩,
  ⟨256, 3, 3297195, 3480227, 221599176884, 218860400180⟩]

private theorem hst_8_13 : statsWU 263 76 31 = (332672, 49874672, 16179968, 8936604368) := by decide +kernel
private theorem hpr_8_13 : checkProfile yB_lit yT_lit pB_8 pT_8 13 6 3 row_8_13 = true :=
  checkProfile_of_stats yStats_276 hst_8_13 (by decide +kernel)

private def row_8_14 : List AQInterval := [
  ⟨244, 4, 1769188, 2068296, 279750865219, 275985439969⟩,
  ⟨248, 4, 2068297, 2323521, 146534892302, 142910250017⟩,
  ⟨253, 4, 2323522, 2544057, 92190885509, 88566243224⟩,
  ⟨258, 4, 2544058, 2769207, 0, 0⟩,
  ⟨264, 4, 2769208, 2965491, 0, 0⟩,
  ⟨268, 4, 2965492, 3071588, 0, 0⟩,
  ⟨252, 3, 3071589, 3378635, 262535182001, 259796405297⟩,
  ⟨257, 3, 3378636, 3480227, 227831171775, 225073441599⟩]

private theorem hst_8_14 : statsWU 262 76 31 = (331200, 49487536, 16106672, 8834787600) := by decide +kernel
private theorem hpr_8_14 : checkProfile yB_lit yT_lit pB_8 pT_8 14 6 3 row_8_14 = true :=
  checkProfile_of_stats yStats_276 hst_8_14 (by decide +kernel)

private def row_8_15 : List AQInterval := [
  ⟨247, 4, 1896969, 2233733, 216854871966, 213136473087⟩,
  ⟨251, 4, 2233734, 2469919, 83430899108, 79853556809⟩,
  ⟨257, 4, 2469920, 2718177, 33310885509, 29709935064⟩,
  ⟨262, 4, 2718178, 2900991, 0, 0⟩,
  ⟨264, 4, 2900992, 2961912, 0, 0⟩,
  ⟨266, 4, 2961913, 3018883, 0, 0⟩,
  ⟨268, 4, 3018884, 3067624, 0, 0⟩,
  ⟨252, 3, 3067625, 3352007, 262535182001, 259796405297⟩,
  ⟨257, 3, 3352008, 3480227, 227831171775, 225073441599⟩]

private theorem hst_8_15 : statsWU 261 76 31 = (329728, 49101872, 16033376, 8733743632) := by decide +kernel
private theorem hpr_8_15 : checkProfile yB_lit yT_lit pB_8 pT_8 15 6 3 row_8_15 = true :=
  checkProfile_of_stats yStats_276 hst_8_15 (by decide +kernel)

private def row_8_16 : List AQInterval := [
  ⟨249, 4, 2024750, 2354264, 149910885509, 146263018139⟩,
  ⟨254, 4, 2354265, 2610068, 20350905925, 16820889364⟩,
  ⟨260, 4, 2610069, 2832408, 0, 0⟩,
  ⟨265, 4, 2832409, 2987183, 0, 0⟩,
  ⟨268, 4, 2987184, 3063574, 0, 0⟩,
  ⟨252, 3, 3063575, 3345137, 262535182001, 259796405297⟩,
  ⟨257, 3, 3345138, 3480227, 227831171775, 225073441599⟩]

private theorem hst_8_16 : statsWU 260 76 31 = (328256, 48717680, 15960080, 8633469520) := by decide +kernel
private theorem hpr_8_16 : checkProfile yB_lit yT_lit pB_8 pT_8 16 6 3 row_8_16 = true :=
  checkProfile_of_stats yStats_276 hst_8_16 (by decide +kernel)

private def row_8_17 : List AQInterval := [
  ⟨252, 4, 2152531, 2449879, 160942865219, 157225245338⟩,
  ⟨256, 4, 2449880, 2678722, 28486892302, 24909749581⟩,
  ⟨261, 4, 2678723, 2862189, 0, 0⟩,
  ⟨266, 4, 2862190, 3010126, 0, 0⟩,
  ⟨269, 4, 3010127, 3076847, 0, 0⟩,
  ⟨252, 3, 3076848, 3337972, 262535182001, 259796405297⟩,
  ⟨257, 3, 3337973, 3480227, 227823171775, 225065444818⟩]

private theorem hst_8_17 : statsWU 259 76 31 = (326784, 48334960, 15886784, 8533962320) := by decide +kernel
private theorem hpr_8_17 : checkProfile yB_lit yT_lit pB_8 pT_8 17 6 3 row_8_17 = true :=
  checkProfile_of_stats yStats_276 hst_8_17 (by decide +kernel)

private def row_8_18 : List AQInterval := [
  ⟨255, 4, 2280312, 2597819, 98206871966, 94536214076⟩,
  ⟨260, 4, 2597820, 2825936, 0, 0⟩,
  ⟨265, 4, 2825937, 2979129, 0, 0⟩,
  ⟨268, 4, 2979130, 3053531, 0, 0⟩,
  ⟨252, 3, 3053532, 3330787, 262527182001, 259788408516⟩,
  ⟨256, 3, 3330788, 3480227, 221591176884, 218852403399⟩]

private theorem hst_8_18 : statsWU 258 76 31 = (325312, 47953712, 15813488, 8435219088) := by decide +kernel
private theorem hpr_8_18 : checkProfile yB_lit yT_lit pB_8 pT_8 18 6 3 row_8_18 = true :=
  checkProfile_of_stats yStats_276 hst_8_18 (by decide +kernel)

private def row_8_19 : List AQInterval := [
  ⟨259, 4, 2408093, 2769349, 39326871966, 35679905916⟩,
  ⟨264, 4, 2769350, 2947031, 0, 0⟩,
  ⟨268, 4, 2947032, 3047525, 0, 0⟩,
  ⟨252, 3, 3047526, 3247180, 327847166675, 325032775661⟩,
  ⟨255, 3, 3247181, 3480227, 215423182001, 212703361988⟩]

private theorem hst_8_19 : statsWU 257 76 31 = (323840, 47573936, 15740192, 8337236880) := by decide +kernel
private theorem hpr_8_19 : checkProfile yB_lit yT_lit pB_8 pT_8 19 6 3 row_8_19 = true :=
  checkProfile_of_stats yStats_276 hst_8_19 (by decide +kernel)

private def row_8_20 : List AQInterval := [
  ⟨262, 4, 2535874, 2883226, 0, 0⟩,
  ⟨266, 4, 2883227, 2995951, 0, 0⟩,
  ⟨269, 4, 2995952, 3059202, 0, 0⟩,
  ⟨252, 3, 3059203, 3316694, 262455182001, 259716437487⟩,
  ⟨256, 3, 3316695, 3480227, 221519176884, 218780432370⟩]

private theorem hst_8_20 : statsWU 256 76 31 = (322368, 47195632, 15666896, 8240012752) := by decide +kernel
private theorem hpr_8_20 : checkProfile yB_lit yT_lit pB_8 pT_8 20 6 3 row_8_20 = true :=
  checkProfile_of_stats yStats_276 hst_8_20 (by decide +kernel)

private def row_8_21 : List AQInterval := [
  ⟨266, 4, 2663655, 2990843, 0, 0⟩,
  ⟨269, 4, 2990844, 3050865, 0, 0⟩,
  ⟨252, 3, 3050866, 3309792, 262367182001, 259628472896⟩,
  ⟨256, 3, 3309793, 3480227, 221431176884, 218692467779⟩]

private theorem hst_8_21 : statsWU 255 76 31 = (320896, 46818800, 15593600, 8143543760) := by decide +kernel
private theorem hpr_8_21 : checkProfile yB_lit yT_lit pB_8 pT_8 21 6 3 row_8_21 = true :=
  checkProfile_of_stats yStats_276 hst_8_21 (by decide +kernel)

private def row_8_22 : List AQInterval := [
  ⟨269, 4, 2791436, 3041372, 0, 0⟩,
  ⟨252, 3, 3041373, 3218880, 326807166675, 323993194131⟩,
  ⟨254, 3, 3218881, 3421762, 274175171775, 271398793932⟩,
  ⟨258, 3, 3421763, 3480227, 168247182001, 165546344431⟩]

private theorem hst_8_22 : statsWU 254 76 31 = (319424, 46443440, 15520304, 8047826960) := by decide +kernel
private theorem hpr_8_22 : checkProfile yB_lit yT_lit pB_8 pT_8 22 6 3 row_8_22 = true :=
  checkProfile_of_stats yStats_276 hst_8_22 (by decide +kernel)

private def row_8_23 : List AQInterval := [
  ⟨272, 4, 2919217, 3046543, 0, 0⟩,
  ⟨252, 3, 3046544, 3209322, 326271166675, 323457409804⟩,
  ⟨254, 3, 3209323, 3415537, 273831171775, 271054932349⟩,
  ⟨258, 3, 3415538, 3480227, 168159182001, 165458379840⟩]

private theorem hst_8_23 : statsWU 253 76 31 = (317952, 46069552, 15447008, 7952859408) := by decide +kernel
private theorem hpr_8_23 : checkProfile yB_lit yT_lit pB_8 pT_8 23 6 3 row_8_23 = true :=
  checkProfile_of_stats yStats_276 hst_8_23 (by decide +kernel)

private def row_8_24 : List AQInterval := [
  ⟨249, 3, 3046998, 3236907, 307463182165, 304706855473⟩,
  ⟨252, 3, 3236908, 3480227, 197063197464, 194400540453⟩]

private theorem hst_8_24 : statsWU 248 76 31 = (310592, 44222192, 15080528, 7489157328) := by decide +kernel
private theorem hpr_8_24 : checkProfile yB_lit yT_lit pB_8 pT_8 24 6 3 row_8_24 = true :=
  checkProfile_of_stats yStats_272 hst_8_24 (by decide +kernel)

private def row_8_25 : List AQInterval := [
  ⟨251, 3, 3174779, 3424998, 254743187255, 252024458483⟩,
  ⟨255, 3, 3424999, 3480227, 149959197464, 147315493925⟩]

private theorem hst_8_25 : statsWU 247 76 31 = (309120, 43857136, 15007232, 7398623440) := by decide +kernel
private theorem hpr_8_25 : checkProfile yB_lit yT_lit pB_8 pT_8 25 6 3 row_8_25 = true :=
  checkProfile_of_stats yStats_272 hst_8_25 (by decide +kernel)

private def group8 : List (ℕ × List AQInterval) := [(3, row_8_3), (4, row_8_4), (5, row_8_5), (6, row_8_6), (7, row_8_7), (8, row_8_8), (9, row_8_9), (10, row_8_10), (11, row_8_11), (12, row_8_12), (13, row_8_13), (14, row_8_14), (15, row_8_15), (16, row_8_16), (17, row_8_17), (18, row_8_18), (19, row_8_19), (20, row_8_20), (21, row_8_21), (22, row_8_22), (23, row_8_23), (24, row_8_24), (25, row_8_25)]

theorem group8_ok : checkGroup 6 3 group8 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_8
  unfold group8
  refine checkGroup_go_cons rfl hpr_8_3 ?_
  refine checkGroup_go_cons rfl hpr_8_4 ?_
  refine checkGroup_go_cons rfl hpr_8_5 ?_
  refine checkGroup_go_cons rfl hpr_8_6 ?_
  refine checkGroup_go_cons rfl hpr_8_7 ?_
  refine checkGroup_go_cons rfl hpr_8_8 ?_
  refine checkGroup_go_cons rfl hpr_8_9 ?_
  refine checkGroup_go_cons rfl hpr_8_10 ?_
  refine checkGroup_go_cons rfl hpr_8_11 ?_
  refine checkGroup_go_cons rfl hpr_8_12 ?_
  refine checkGroup_go_cons rfl hpr_8_13 ?_
  refine checkGroup_go_cons rfl hpr_8_14 ?_
  refine checkGroup_go_cons rfl hpr_8_15 ?_
  refine checkGroup_go_cons rfl hpr_8_16 ?_
  refine checkGroup_go_cons rfl hpr_8_17 ?_
  refine checkGroup_go_cons rfl hpr_8_18 ?_
  refine checkGroup_go_cons rfl hpr_8_19 ?_
  refine checkGroup_go_cons rfl hpr_8_20 ?_
  refine checkGroup_go_cons rfl hpr_8_21 ?_
  refine checkGroup_go_cons rfl hpr_8_22 ?_
  refine checkGroup_go_cons rfl hpr_8_23 ?_
  refine checkGroup_go_cons rfl hpr_8_24 ?_
  refine checkGroup_go_cons rfl hpr_8_25 ?_
  exact checkGroup_go_nil

private def pB_9 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1461)) (.node (.leaf 2954) (.leaf 4487))) (.node (.node (.leaf 7469) (.leaf 10520)) (.node (.leaf 13641) (.leaf 18203)))) (.node (.node (.node (.leaf 22862) (.leaf 27624)) (.node (.leaf 33811) (.leaf 40125))) (.node (.node (.leaf 46568) (.leaf 54421)) (.node (.leaf 62425) (.leaf 70584))))) (.node (.node (.node (.node (.leaf 80133) (.leaf 89856)) (.node (.leaf 99756) (.leaf 111024))) (.node (.node (.leaf 122486) (.leaf 134144)) (.node (.leaf 147145) (.leaf 160357)))) (.node (.node (.node (.leaf 173781) (.leaf 188520)) (.node (.leaf 203484) (.leaf 218673))) (.node (.node (.leaf 235146) (.leaf 251855)) (.node (.leaf 268799) (.leaf 286993)))))) (.node (.node (.node (.node (.node (.leaf 305431) (.leaf 324111)) (.node (.leaf 344004) (.leaf 364147))) (.node (.node (.leaf 384537) (.leaf 406103)) (.node (.leaf 427923) (.leaf 449996)))) (.node (.node (.node (.leaf 473205) (.leaf 496674)) (.node (.leaf 520398) (.leaf 545221))) (.node (.node (.leaf 570305) (.leaf 595650)) (.node (.leaf 622051) (.leaf 648719))))) (.node (.node (.node (.node (.leaf 675647) (.leaf 703594)) (.node (.leaf 731806) (.leaf 760284))) (.node (.node (.leaf 789735) (.leaf 819457)) (.node (.leaf 849442) (.leaf 880363)))) (.node (.node (.node (.leaf 911552) (.leaf 943010)) (.node (.leaf 975358) (.leaf 1007980))) (.node (.node (.leaf 1040868) (.leaf 1074609)) (.node (.leaf 1108621) (.leaf 1142905))))))) (.node (.node (.node (.node (.node (.node (.leaf 1177996) (.leaf 1213364)) (.node (.leaf 1249001) (.leaf 1285408))) (.node (.node (.leaf 1322089) (.leaf 1359045)) (.node (.leaf 1396725) (.leaf 1434685)))) (.node (.node (.node (.leaf 1472917) (.leaf 1511836)) (.node (.leaf 1551032) (.leaf 1590506))) (.node (.node (.leaf 1630621) (.leaf 1671019)) (.node (.leaf 1711692) (.leaf 1752969))))) (.node (.node (.node (.node (.leaf 1794526) (.leaf 1836364)) (.node (.leaf 1878760) (.leaf 1921442))) (.node (.node (.leaf 1964402) (.leaf 2007883)) (.node (.leaf 2051647) (.leaf 2095695)))) (.node (.node (.node (.leaf 2140218) (.leaf 2185030)) (.node (.leaf 2230123) (.leaf 2275654))) (.node (.node (.leaf 2321471) (.leaf 2367575)) (.node (.leaf 2414071) (.leaf 2460859)))))) (.node (.node (.node (.node (.node (.leaf 2507931) (.leaf 2555358)) (.node (.leaf 2603074) (.leaf 2651080))) (.node (.node (.leaf 2699395) (.leaf 2748005)) (.node (.leaf 2796902) (.leaf 2846071)))) (.node (.node (.node (.leaf 2895533) (.leaf 2945245)) (.node (.leaf 2995227) (.leaf 3045466))) (.node (.node (.leaf 3095953) (.leaf 3146674)) (.node (.leaf 3197651) (.leaf 3248840))))) (.node (.node (.node (.node (.leaf 3300262) (.leaf 3351905)) (.node (.leaf 3403759) (.leaf 3455811))) (.node (.node (.leaf 3508084) (.leaf 3560533)) (.node (.leaf 3613180) (.leaf 3666014)))) (.node (.node (.node (.leaf 3719024) (.leaf 3772199)) (.node (.leaf 3825529) (.leaf 3879004))) (.node (.node (.leaf 3932614) (.leaf 3986350)) (.node (.leaf 4040203) (.leaf 4094164)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4148225) (.leaf 4202378)) (.node (.leaf 4256615) (.leaf 4310929))) (.node (.node (.leaf 4365313) (.leaf 4419760)) (.node (.leaf 4474264) (.leaf 4528819)))) (.node (.node (.node (.leaf 4583419) (.leaf 4638059)) (.node (.leaf 4692734) (.leaf 4747439))) (.node (.node (.leaf 4802170) (.leaf 4856923)) (.node (.leaf 4911694) (.leaf 4966480))))) (.node (.node (.node (.node (.leaf 5021278) (.leaf 5076085)) (.node (.leaf 5130899) (.leaf 5185718))) (.node (.node (.leaf 5240540) (.leaf 5295364)) (.node (.leaf 5350189) (.leaf 5405014)))) (.node (.node (.node (.leaf 5459839) (.leaf 5514664)) (.node (.leaf 5569489) (.leaf 5624314))) (.node (.node (.leaf 5679139) (.leaf 5733964)) (.node (.leaf 5788789) (.leaf 5843614)))))) (.node (.node (.node (.node (.node (.leaf 5898439) (.leaf 5953264)) (.node (.leaf 6008089) (.leaf 6062914))) (.node (.node (.leaf 6117739) (.leaf 6172564)) (.node (.leaf 6227389) (.leaf 6282214)))) (.node (.node (.node (.leaf 6337039) (.leaf 6391864)) (.node (.leaf 6446689) (.leaf 6501514))) (.node (.node (.leaf 6556339) (.leaf 6611164)) (.node (.leaf 6665989) (.leaf 6720814))))) (.node (.node (.node (.node (.leaf 6775639) (.leaf 6830464)) (.node (.leaf 6885289) (.leaf 6940114))) (.node (.node (.leaf 6994939) (.leaf 7049764)) (.node (.leaf 7104589) (.leaf 7159414)))) (.node (.node (.node (.leaf 7214239) (.leaf 7269064)) (.node (.leaf 7323889) (.leaf 7378714))) (.node (.node (.leaf 7433539) (.leaf 7488364)) (.node (.leaf 7543189) (.leaf 7598014))))))) (.node (.node (.node (.node (.node (.node (.leaf 7652839) (.leaf 7707664)) (.node (.leaf 7762489) (.leaf 7817314))) (.node (.node (.leaf 7872139) (.leaf 7926964)) (.node (.leaf 7981789) (.leaf 8036614)))) (.node (.node (.node (.leaf 8091439) (.leaf 8146264)) (.node (.leaf 8201089) (.leaf 8255914))) (.node (.node (.leaf 8310739) (.leaf 8365564)) (.node (.leaf 8420389) (.leaf 8475214))))) (.node (.node (.node (.node (.leaf 8530039) (.leaf 8584864)) (.node (.leaf 8639689) (.leaf 8694514))) (.node (.node (.leaf 8749339) (.leaf 8804164)) (.node (.leaf 8858989) (.leaf 8913814)))) (.node (.node (.node (.leaf 8968639) (.leaf 9023464)) (.node (.leaf 9078289) (.leaf 9133114))) (.node (.node (.leaf 9187939) (.leaf 9242764)) (.node (.leaf 9297589) (.leaf 9352414)))))) (.node (.node (.node (.node (.node (.leaf 9407239) (.leaf 9462064)) (.node (.leaf 9516889) (.leaf 9571714))) (.node (.node (.leaf 9626539) (.leaf 9681364)) (.node (.leaf 9736189) (.leaf 9791014)))) (.node (.node (.node (.leaf 9845839) (.leaf 9900664)) (.node (.leaf 9955489) (.leaf 10010314))) (.node (.node (.leaf 10065139) (.leaf 10119964)) (.node (.leaf 10174789) (.leaf 10229614))))) (.node (.node (.node (.node (.leaf 10284439) (.leaf 10339264)) (.node (.leaf 10394089) (.leaf 10448914))) (.node (.node (.leaf 10503739) (.leaf 10558564)) (.node (.leaf 10613389) (.leaf 10668214)))) (.node (.node (.node (.leaf 10723039) (.leaf 10777864)) (.node (.leaf 10832689) (.leaf 10887514))) (.node (.node (.leaf 10942339) (.leaf 10997164)) (.node (.leaf 11051989) (.leaf 11106814))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11161639) (.leaf 11216464)) (.node (.leaf 11271289) (.leaf 11326114))) (.node (.node (.leaf 11380939) (.leaf 11435764)) (.node (.leaf 11490589) (.leaf 11545414)))) (.node (.node (.node (.leaf 11600239) (.leaf 11655064)) (.node (.leaf 11709889) (.leaf 11764714))) (.node (.node (.leaf 11819539) (.leaf 11874364)) (.node (.leaf 11929189) (.leaf 11984014))))) (.node (.node (.node (.node (.leaf 12038839) (.leaf 12093664)) (.node (.leaf 12148489) (.leaf 12203314))) (.node (.node (.leaf 12258139) (.leaf 12312964)) (.node (.leaf 12367789) (.leaf 12422614)))) (.node (.node (.node (.leaf 12477439) (.leaf 12532264)) (.node (.leaf 12587089) (.leaf 12641914))) (.node (.node (.leaf 12696739) (.leaf 12751564)) (.node (.leaf 12806389) (.leaf 12861214)))))) (.node (.node (.node (.node (.node (.leaf 12916039) (.leaf 12970864)) (.node (.leaf 13025689) (.leaf 13080514))) (.node (.node (.leaf 13135339) (.leaf 13190164)) (.node (.leaf 13244989) (.leaf 13299814)))) (.node (.node (.node (.leaf 13354639) (.leaf 13409464)) (.node (.leaf 13464289) (.leaf 13519114))) (.node (.node (.leaf 13573939) (.leaf 13628764)) (.node (.leaf 13683589) (.leaf 13738414))))) (.node (.node (.node (.node (.leaf 13793239) (.leaf 13848064)) (.node (.leaf 13902889) (.leaf 13957714))) (.node (.node (.leaf 14012539) (.leaf 14067364)) (.node (.leaf 14122189) (.leaf 14177014)))) (.node (.node (.node (.leaf 14231839) (.leaf 14286664)) (.node (.leaf 14341489) (.leaf 14396314))) (.node (.node (.leaf 14451139) (.leaf 14505964)) (.node (.leaf 14560789) (.leaf 14615614))))))) (.node (.node (.node (.node (.node (.node (.leaf 14670439) (.leaf 14725264)) (.node (.leaf 14780089) (.leaf 14834914))) (.node (.node (.leaf 14889739) (.leaf 14944564)) (.node (.leaf 14999389) (.leaf 15054214)))) (.node (.node (.node (.leaf 15109039) (.leaf 15163864)) (.node (.leaf 15218689) (.leaf 15273514))) (.node (.node (.leaf 15328339) (.leaf 15383164)) (.node (.leaf 15437989) (.leaf 15492814))))) (.node (.node (.node (.node (.leaf 15547639) (.leaf 15602464)) (.node (.leaf 15657289) (.leaf 15712114))) (.node (.node (.leaf 15766939) (.leaf 15821764)) (.node (.leaf 15876589) (.leaf 15931414)))) (.node (.node (.node (.leaf 15986239) (.leaf 16041064)) (.node (.leaf 16095889) (.leaf 16150714))) (.node (.node (.leaf 16205539) (.leaf 16260364)) (.node (.leaf 16315189) (.leaf 16370014)))))) (.node (.node (.node (.node (.node (.leaf 16424839) (.leaf 16479664)) (.node (.leaf 16534489) (.leaf 16589314))) (.node (.node (.leaf 16644139) (.leaf 16698964)) (.node (.leaf 16753789) (.leaf 16808614)))) (.node (.node (.node (.leaf 16863439) (.leaf 16918264)) (.node (.leaf 16973089) (.leaf 17027914))) (.node (.node (.leaf 17082739) (.leaf 17137564)) (.node (.leaf 17192389) (.leaf 17247214))))) (.node (.node (.node (.node (.leaf 17302039) (.leaf 17356864)) (.node (.leaf 17411689) (.leaf 17466514))) (.node (.node (.leaf 17521339) (.leaf 17576164)) (.node (.leaf 17630989) (.leaf 17685814)))) (.node (.node (.node (.leaf 17740639) (.leaf 17795464)) (.node (.leaf 17850289) (.leaf 17905114))) (.node (.node (.leaf 17959939) (.leaf 18014764)) (.node (.leaf 18069589) (.leaf 18124414)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18179239) (.leaf 18234064)) (.node (.leaf 18288889) (.leaf 18343714))) (.node (.node (.leaf 18398539) (.leaf 18453364)) (.node (.leaf 18508189) (.leaf 18563014)))) (.node (.node (.node (.leaf 18617839) (.leaf 18672664)) (.node (.leaf 18727489) (.leaf 18782314))) (.node (.node (.leaf 18837139) (.leaf 18891964)) (.node (.leaf 18946789) (.leaf 19001614))))) (.node (.node (.node (.node (.leaf 19056439) (.leaf 19111264)) (.node (.leaf 19166089) (.leaf 19220914))) (.node (.node (.leaf 19275739) (.leaf 19330564)) (.node (.leaf 19385389) (.leaf 19440214)))) (.node (.node (.node (.leaf 19495039) (.leaf 19549864)) (.node (.leaf 19604689) (.leaf 19659514))) (.node (.node (.leaf 19714339) (.leaf 19769164)) (.node (.leaf 19823989) (.leaf 19878814)))))) (.node (.node (.node (.node (.node (.leaf 19933639) (.leaf 19988464)) (.node (.leaf 20043289) (.leaf 20098114))) (.node (.node (.leaf 20152939) (.leaf 20207764)) (.node (.leaf 20262589) (.leaf 20317414)))) (.node (.node (.node (.leaf 20372239) (.leaf 20427064)) (.node (.leaf 20481889) (.leaf 20536714))) (.node (.node (.leaf 20591539) (.leaf 20646364)) (.node (.leaf 20701189) (.leaf 20756014))))) (.node (.node (.node (.node (.leaf 20810839) (.leaf 20865664)) (.node (.leaf 20920489) (.leaf 20975314))) (.node (.node (.leaf 21030139) (.leaf 21084964)) (.node (.leaf 21139789) (.leaf 21194614)))) (.node (.node (.node (.leaf 21249439) (.leaf 21304264)) (.node (.leaf 21359089) (.leaf 21413914))) (.node (.node (.leaf 21468739) (.leaf 21523564)) (.node (.leaf 21578389) (.leaf 21633214))))))) (.node (.node (.node (.node (.node (.node (.leaf 21688039) (.leaf 21742864)) (.node (.leaf 21797689) (.leaf 21852514))) (.node (.node (.leaf 21907339) (.leaf 21962164)) (.node (.leaf 22016989) (.leaf 22071814)))) (.node (.node (.node (.leaf 22126639) (.leaf 22181464)) (.node (.leaf 22236289) (.leaf 22291114))) (.node (.node (.leaf 22345939) (.leaf 22400764)) (.node (.leaf 22455589) (.leaf 22510414))))) (.node (.node (.node (.node (.leaf 22565239) (.leaf 22620064)) (.node (.leaf 22674889) (.leaf 22729714))) (.node (.node (.leaf 22784539) (.leaf 22839364)) (.node (.leaf 22894189) (.leaf 22949014)))) (.node (.node (.node (.leaf 23003839) (.leaf 23058664)) (.node (.leaf 23113489) (.leaf 23168314))) (.node (.node (.leaf 23223139) (.leaf 23277964)) (.node (.leaf 23332789) (.leaf 23387614)))))) (.node (.node (.node (.node (.node (.leaf 23442439) (.leaf 23497264)) (.node (.leaf 23552089) (.leaf 23606914))) (.node (.node (.leaf 23661739) (.leaf 23716564)) (.node (.leaf 23771389) (.leaf 23826214)))) (.node (.node (.node (.leaf 23881039) (.leaf 23935864)) (.node (.leaf 23990689) (.leaf 24045514))) (.node (.node (.leaf 24100339) (.leaf 24155164)) (.node (.leaf 24209989) (.leaf 24264814))))) (.node (.node (.node (.node (.leaf 24319639) (.leaf 24374464)) (.node (.leaf 24429289) (.leaf 24484114))) (.node (.node (.leaf 24538939) (.leaf 24593764)) (.node (.leaf 24648589) (.leaf 24703414)))) (.node (.node (.node (.leaf 24758239) (.leaf 24813064)) (.node (.leaf 24867889) (.leaf 24922714))) (.node (.node (.leaf 24977539) (.leaf 25032364)) (.node (.leaf 25087189) (.leaf 25142014))))))))))
private def pT_9 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27338))) (.node (.node (.leaf 30378) (.leaf 33662)) (.node (.leaf 37203) (.leaf 41011)))) (.node (.node (.node (.leaf 45100) (.leaf 49480)) (.node (.leaf 54165) (.leaf 59165))) (.node (.node (.leaf 64495) (.leaf 70164)) (.node (.leaf 76188) (.leaf 82576))))) (.node (.node (.node (.node (.leaf 89344) (.leaf 96501)) (.node (.leaf 104064) (.leaf 112041))) (.node (.node (.leaf 120450) (.leaf 129299)) (.node (.leaf 138605) (.leaf 148377)))) (.node (.node (.node (.leaf 158632) (.leaf 169378)) (.node (.leaf 180633) (.leaf 192405))) (.node (.node (.leaf 204711) (.leaf 217560)) (.node (.leaf 230969) (.leaf 244946))))))) (.node (.node (.node (.node (.node (.node (.leaf 259509) (.leaf 274666)) (.node (.leaf 290434) (.leaf 306822))) (.node (.node (.leaf 323847) (.leaf 341517)) (.node (.leaf 359850) (.leaf 378854)))) (.node (.node (.node (.leaf 398546) (.leaf 418935)) (.node (.leaf 440038) (.leaf 461863))) (.node (.node (.leaf 484428) (.leaf 507741)) (.node (.leaf 531819) (.leaf 556671))))) (.node (.node (.node (.node (.leaf 582314) (.leaf 608756)) (.node (.leaf 636015) (.leaf 664099))) (.node (.node (.leaf 693025) (.leaf 722802)) (.node (.leaf 753447) (.leaf 784968)))) (.node (.node (.node (.leaf 817383) (.leaf 850700)) (.node (.leaf 884936) (.leaf 920100))) (.node (.node (.leaf 956209) (.leaf 993271)) (.node (.leaf 1031304) (.leaf 1070316)))))) (.node (.node (.node (.node (.node (.leaf 1110324) (.leaf 1151337)) (.node (.leaf 1193372) (.leaf 1236437))) (.node (.node (.leaf 1280550) (.leaf 1325719)) (.node (.leaf 1371961) (.leaf 1419285)))) (.node (.node (.node (.leaf 1467707) (.leaf 1517236)) (.node (.leaf 1567888) (.leaf 1619672))) (.node (.node (.leaf 1672603) (.leaf 1726691)) (.node (.leaf 1781950) (.leaf 1838390))))) (.node (.node (.node (.node (.leaf 1896025) (.leaf 1954865)) (.node (.leaf 2014923) (.leaf 2076210))) (.node (.node (.leaf 2138738) (.leaf 2202518)) (.node (.leaf 2267562) (.leaf 2333881)))) (.node (.node (.node (.leaf 2401486) (.leaf 2470388)) (.node (.leaf 2540597) (.leaf 2612123))) (.node (.node (.leaf 2684976) (.leaf 2759165)) (.node (.leaf 2834699) (.leaf 2911587)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2989837) (.leaf 3069457)) (.node (.leaf 3150455) (.leaf 3232838))) (.node (.node (.leaf 3316613) (.leaf 3401787)) (.node (.leaf 3488366) (.leaf 3576356)))) (.node (.node (.node (.leaf 3665763) (.leaf 3756592)) (.node (.leaf 3848848) (.leaf 3942536))) (.node (.node (.leaf 4037660) (.leaf 4134224)) (.node (.leaf 4232232) (.leaf 4331687))))) (.node (.node (.node (.node (.leaf 4432592) (.leaf 4534950)) (.node (.leaf 4638763) (.leaf 4744033))) (.node (.node (.leaf 4850762) (.leaf 4958951)) (.node (.leaf 5068601) (.leaf 5179713)))) (.node (.node (.node (.leaf 5292287) (.leaf 5406323)) (.node (.leaf 5521821) (.leaf 5638781))) (.node (.node (.leaf 5757203) (.leaf 5877087)) (.node (.leaf 5998433) (.leaf 6121241)))))) (.node (.node (.node (.node (.node (.leaf 6245511) (.leaf 6371243)) (.node (.leaf 6498437) (.leaf 6627093))) (.node (.node (.leaf 6757211) (.leaf 6888791)) (.node (.leaf 7021833) (.leaf 7156337)))) (.node (.node (.node (.leaf 7292303) (.leaf 7429731)) (.node (.leaf 7568621) (.leaf 7708973))) (.node (.node (.leaf 7850787) (.leaf 7994063)) (.node (.leaf 8138801) (.leaf 8285001))))) (.node (.node (.node (.node (.leaf 8432663) (.leaf 8581787)) (.node (.leaf 8732373) (.leaf 8884421))) (.node (.node (.leaf 9037931) (.leaf 9192903)) (.node (.leaf 9349337) (.leaf 9507233)))) (.node (.node (.node (.leaf 9666591) (.leaf 9827411)) (.node (.leaf 9989693) (.leaf 10153437))) (.node (.node (.leaf 10318643) (.leaf 10485311)) (.node (.leaf 10653441) (.leaf 10823033))))))) (.node (.node (.node (.node (.node (.node (.leaf 10994087) (.leaf 11166603)) (.node (.leaf 11340581) (.leaf 11516021))) (.node (.node (.leaf 11692923) (.leaf 11871287)) (.node (.leaf 12051113) (.leaf 12232401)))) (.node (.node (.node (.leaf 12415151) (.leaf 12599363)) (.node (.leaf 12785037) (.leaf 12972173))) (.node (.node (.leaf 13160771) (.leaf 13350831)) (.node (.leaf 13542353) (.leaf 13735337))))) (.node (.node (.node (.node (.leaf 13929783) (.leaf 14125691)) (.node (.leaf 14323061) (.leaf 14521893))) (.node (.node (.leaf 14722187) (.leaf 14923943)) (.node (.leaf 15127161) (.leaf 15331841)))) (.node (.node (.node (.leaf 15537983) (.leaf 15745587)) (.node (.leaf 15954653) (.leaf 16165181))) (.node (.node (.leaf 16377171) (.leaf 16590623)) (.node (.leaf 16805537) (.leaf 17021913)))))) (.node (.node (.node (.node (.node (.leaf 17239751) (.leaf 17459051)) (.node (.leaf 17679813) (.leaf 17902037))) (.node (.node (.leaf 18125723) (.leaf 18350871)) (.node (.leaf 18577481) (.leaf 18805553)))) (.node (.node (.node (.leaf 19035087) (.leaf 19266083)) (.node (.leaf 19498541) (.leaf 19732461))) (.node (.node (.leaf 19967843) (.leaf 20204687)) (.node (.leaf 20442993) (.leaf 20682761))))) (.node (.node (.node (.node (.leaf 20923991) (.leaf 21166683)) (.node (.leaf 21410837) (.leaf 21656453))) (.node (.node (.leaf 21903531) (.leaf 22152071)) (.node (.leaf 22402073) (.leaf 22653537)))) (.node (.node (.node (.leaf 22906463) (.leaf 23160851)) (.node (.leaf 23416701) (.leaf 23674013))) (.node (.node (.leaf 23932787) (.leaf 24193023)) (.node (.leaf 24454721) (.leaf 24717881))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24982503) (.leaf 25248587)) (.node (.leaf 25516133) (.leaf 25785141))) (.node (.node (.leaf 26055611) (.leaf 26327543)) (.node (.leaf 26600937) (.leaf 26875793)))) (.node (.node (.node (.leaf 27152111) (.leaf 27429891)) (.node (.leaf 27709133) (.leaf 27989837))) (.node (.node (.leaf 28272003) (.leaf 28555631)) (.node (.leaf 28840721) (.leaf 29127273))))) (.node (.node (.node (.node (.leaf 29415287) (.leaf 29704763)) (.node (.leaf 29995701) (.leaf 30288101))) (.node (.node (.leaf 30581963) (.leaf 30877287)) (.node (.leaf 31174073) (.leaf 31472321)))) (.node (.node (.node (.leaf 31772031) (.leaf 32073203)) (.node (.leaf 32375837) (.leaf 32679933))) (.node (.node (.leaf 32985491) (.leaf 33292511)) (.node (.leaf 33600993) (.leaf 33910937)))))) (.node (.node (.node (.node (.node (.leaf 34222343) (.leaf 34535211)) (.node (.leaf 34849541) (.leaf 35165333))) (.node (.node (.leaf 35482587) (.leaf 35801303)) (.node (.leaf 36121481) (.leaf 36443121)))) (.node (.node (.node (.leaf 36766223) (.leaf 37090787)) (.node (.leaf 37416813) (.leaf 37744301))) (.node (.node (.leaf 38073251) (.leaf 38403663)) (.node (.leaf 38735537) (.leaf 39068873))))) (.node (.node (.node (.node (.leaf 39403671) (.leaf 39739931)) (.node (.leaf 40077653) (.leaf 40416837))) (.node (.node (.leaf 40757483) (.leaf 41099591)) (.node (.leaf 41443161) (.leaf 41788193)))) (.node (.node (.node (.leaf 42134687) (.leaf 42482643)) (.node (.leaf 42832061) (.leaf 43182941))) (.node (.node (.leaf 43535283) (.leaf 43889087)) (.node (.leaf 44244353) (.leaf 44601081))))))) (.node (.node (.node (.node (.node (.node (.leaf 44959271) (.leaf 45318923)) (.node (.leaf 45680037) (.leaf 46042613))) (.node (.node (.leaf 46406651) (.leaf 46772151)) (.node (.leaf 47139113) (.leaf 47507537)))) (.node (.node (.node (.leaf 47877423) (.leaf 48248771)) (.node (.leaf 48621581) (.leaf 48995853))) (.node (.node (.leaf 49371587) (.leaf 49748783)) (.node (.leaf 50127441) (.leaf 50507561))))) (.node (.node (.node (.node (.leaf 50889143) (.leaf 51272187)) (.node (.leaf 51656693) (.leaf 52042661))) (.node (.node (.leaf 52430091) (.leaf 52818983)) (.node (.leaf 53209337) (.leaf 53601153)))) (.node (.node (.node (.leaf 53994431) (.leaf 54389171)) (.node (.leaf 54785373) (.leaf 55183037))) (.node (.node (.leaf 55582163) (.leaf 55982751)) (.node (.leaf 56384801) (.leaf 56788313)))))) (.node (.node (.node (.node (.node (.leaf 57193287) (.leaf 57599723)) (.node (.leaf 58007621) (.leaf 58416981))) (.node (.node (.leaf 58827803) (.leaf 59240087)) (.node (.leaf 59653833) (.leaf 60069041)))) (.node (.node (.node (.leaf 60485711) (.leaf 60903843)) (.node (.leaf 61323437) (.leaf 61744493))) (.node (.node (.leaf 62167011) (.leaf 62590991)) (.node (.leaf 63016433) (.leaf 63443337))))) (.node (.node (.node (.node (.leaf 63871703) (.leaf 64301531)) (.node (.leaf 64732821) (.leaf 65165573))) (.node (.node (.leaf 65599787) (.leaf 66035463)) (.node (.leaf 66472601) (.leaf 66911201)))) (.node (.node (.node (.leaf 67351263) (.leaf 67792787)) (.node (.leaf 68235773) (.leaf 68680221))) (.node (.node (.leaf 69126131) (.leaf 69573503)) (.node (.leaf 70022337) (.leaf 70472633)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 70924391) (.leaf 71377611)) (.node (.leaf 71832293) (.leaf 72288437))) (.node (.node (.leaf 72746043) (.leaf 73205111)) (.node (.leaf 73665641) (.leaf 74127633)))) (.node (.node (.node (.leaf 74591087) (.leaf 75056003)) (.node (.leaf 75522381) (.leaf 75990221))) (.node (.node (.leaf 76459523) (.leaf 76930287)) (.node (.leaf 77402513) (.leaf 77876201))))) (.node (.node (.node (.node (.leaf 78351351) (.leaf 78827963)) (.node (.leaf 79306037) (.leaf 79785573))) (.node (.node (.leaf 80266571) (.leaf 80749031)) (.node (.leaf 81232953) (.leaf 81718337)))) (.node (.node (.node (.leaf 82205183) (.leaf 82693491)) (.node (.leaf 83183261) (.leaf 83674493))) (.node (.node (.leaf 84167187) (.leaf 84661343)) (.node (.leaf 85156961) (.leaf 85654041)))))) (.node (.node (.node (.node (.node (.leaf 86152583) (.leaf 86652587)) (.node (.leaf 87154053) (.leaf 87656981))) (.node (.node (.leaf 88161371) (.leaf 88667223)) (.node (.leaf 89174537) (.leaf 89683313)))) (.node (.node (.node (.leaf 90193551) (.leaf 90705251)) (.node (.leaf 91218413) (.leaf 91733037))) (.node (.node (.leaf 92249123) (.leaf 92766671)) (.node (.leaf 93285681) (.leaf 93806153))))) (.node (.node (.node (.node (.leaf 94328087) (.leaf 94851483)) (.node (.leaf 95376341) (.leaf 95902661))) (.node (.node (.leaf 96430443) (.leaf 96959687)) (.node (.leaf 97490393) (.leaf 98022561)))) (.node (.node (.node (.leaf 98556191) (.leaf 99091283)) (.node (.leaf 99627837) (.leaf 100165853))) (.node (.node (.leaf 100705331) (.leaf 101246271)) (.node (.leaf 101788673) (.leaf 102332537))))))) (.node (.node (.node (.node (.node (.node (.leaf 102877863) (.leaf 103424651)) (.node (.leaf 103972901) (.leaf 104522613))) (.node (.node (.leaf 105073787) (.leaf 105626423)) (.node (.leaf 106180521) (.leaf 106736081)))) (.node (.node (.node (.leaf 107293103) (.leaf 107851587)) (.node (.leaf 108411533) (.leaf 108972941))) (.node (.node (.leaf 109535811) (.leaf 110100143)) (.node (.leaf 110665937) (.leaf 111233193))))) (.node (.node (.node (.node (.leaf 111801911) (.leaf 112372091)) (.node (.leaf 112943733) (.leaf 113516837))) (.node (.node (.leaf 114091403) (.leaf 114667431)) (.node (.leaf 115244921) (.leaf 115823873)))) (.node (.node (.node (.leaf 116404287) (.leaf 116986163)) (.node (.leaf 117569501) (.leaf 118154301))) (.node (.node (.leaf 118740563) (.leaf 119328287)) (.node (.leaf 119917473) (.leaf 120508121)))))) (.node (.node (.node (.node (.node (.leaf 121100231) (.leaf 121693803)) (.node (.leaf 122288837) (.leaf 122885333))) (.node (.node (.leaf 123483291) (.leaf 124082711)) (.node (.leaf 124683593) (.leaf 125285937)))) (.node (.node (.node (.leaf 125889743) (.leaf 126495011)) (.node (.leaf 127101741) (.leaf 127709933))) (.node (.node (.leaf 128319587) (.leaf 128930703)) (.node (.leaf 129543281) (.leaf 130157321))))) (.node (.node (.node (.node (.leaf 130772823) (.leaf 131389787)) (.node (.leaf 132008213) (.leaf 132628101))) (.node (.node (.leaf 133249451) (.leaf 133872263)) (.node (.leaf 134496537) (.leaf 135122273)))) (.node (.node (.node (.leaf 135749471) (.leaf 136378131)) (.node (.leaf 137008253) (.leaf 137639837))) (.node (.node (.leaf 138272883) (.leaf 138907391)) (.node (.leaf 139543361) (.leaf 140180793))))))))))

private theorem hpT_9 : buildWUTables (W_BIG - 7) (U_BIG - 1) = (pB_9, pT_9) := by decide +kernel

private def row_9_6 : List AQInterval := [
  ⟨229, 5, 743649, 1150959, 195862577324, 191204172503⟩,
  ⟨234, 5, 1150960, 1366442, 44854619635, 40393175767⟩,
  ⟨240, 5, 1366443, 1555496, 0, 0⟩,
  ⟨246, 5, 1555497, 1709735, 0, 0⟩,
  ⟨237, 4, 1709736, 1833384, 220214912752, 216626452027⟩,
  ⟨242, 4, 1833385, 2080411, 165598905925, 162010445200⟩,
  ⟨248, 4, 2080412, 2347576, 115094892302, 111482900687⟩,
  ⟨230, 2, 2347577, 3480227, 0, 0⟩]

private theorem hst_9_6 : statsWU 270 75 33 = (341377, 52303781, 16540235, 9607320279) := by decide +kernel
private theorem hpr_9_6 : checkProfile yB_lit yT_lit pB_9 pT_9 6 7 1 row_9_6 = true :=
  checkProfile_of_stats yStats_276 hst_9_6 (by decide +kernel)

private def row_9_7 : List AQInterval := [
  ⟨232, 5, 871430, 1228075, 201798552204, 197056897605⟩,
  ⟨236, 5, 1228076, 1423312, 49078602654, 44560797315⟩,
  ⟨242, 5, 1423313, 1607782, 0, 0⟩,
  ⟨247, 5, 1607783, 1729452, 0, 0⟩,
  ⟨238, 4, 1729453, 1874985, 224078905925, 220466914310⟩,
  ⟨243, 4, 1874986, 2117537, 169542899108, 165930907493⟩,
  ⟨249, 4, 2117538, 2380063, 119230885509, 115595363004⟩,
  ⟨255, 4, 2380064, 2660183, 0, 0⟩,
  ⟨202, 0, 2660184, 3480227, 0, 0⟩]

private theorem hst_9_7 : statsWU 269 75 33 = (339915, 51909041, 16467832, 9500740479) := by decide +kernel
private theorem hpr_9_7 : checkProfile yB_lit yT_lit pB_9 pT_9 7 7 1 row_9_7 = true :=
  checkProfile_of_stats yStats_276 hst_9_7 (by decide +kernel)

private def row_9_8 : List AQInterval := [
  ⟨236, 5, 999211, 1380017, 129390560551, 124704910114⟩,
  ⟨241, 5, 1380018, 1578441, 0, 0⟩,
  ⟨243, 5, 1578442, 1631559, 0, 0⟩,
  ⟨246, 5, 1631560, 1703960, 0, 0⟩,
  ⟨240, 4, 1703961, 1955778, 232046892302, 228387842126⟩,
  ⟨245, 4, 1955779, 2190097, 177702885509, 174043835333⟩,
  ⟨250, 4, 2190098, 2449207, 48638905925, 45097506980⟩,
  ⟨256, 4, 2449208, 2694055, 0, 0⟩,
  ⟨247, 3, 2694056, 3480227, 0, 0⟩]

private theorem hst_9_8 : statsWU 268 75 33 = (338453, 51515763, 16395429, 9394948697) := by decide +kernel
private theorem hpr_9_8 : checkProfile yB_lit yT_lit pB_9 pT_9 8 7 1 row_9_8 = true :=
  checkProfile_of_stats yStats_276 hst_9_8 (by decide +kernel)

private def row_9_9 : List AQInterval := [
  ⟨239, 5, 1126992, 1500004, 54846577324, 50244913816⟩,
  ⟨244, 5, 1500005, 1653771, 0, 0⟩,
  ⟨238, 4, 1653772, 1867124, 224078905925, 220466914310⟩,
  ⟨243, 4, 1867125, 2110705, 169542899108, 165930907493⟩,
  ⟨249, 4, 2110706, 2373839, 119222885509, 115587366223⟩,
  ⟨255, 4, 2373840, 2654410, 0, 0⟩,
  ⟨258, 4, 2654411, 2760976, 0, 0⟩,
  ⟨248, 3, 2760977, 3221553, 345015171775, 342210289687⟩,
  ⟨203, 0, 3221554, 3480227, 0, 0⟩]

private theorem hst_9_9 : statsWU 267 75 33 = (336991, 51123947, 16323026, 9289942009) := by decide +kernel
private theorem hpr_9_9 : checkProfile yB_lit yT_lit pB_9 pT_9 9 7 1 row_9_9 = true :=
  checkProfile_of_stats yStats_276 hst_9_9 (by decide +kernel)

private def row_9_10 : List AQInterval := [
  ⟨243, 5, 1254773, 1591013, 62118543885, 57406314165⟩,
  ⟨247, 5, 1591014, 1719165, 0, 0⟩,
  ⟨240, 4, 1719166, 1948239, 231974892302, 228315871097⟩,
  ⟨245, 4, 1948240, 2183639, 177630885509, 173971864304⟩,
  ⟨250, 4, 2183640, 2443107, 48638905925, 45097506980⟩,
  ⟨256, 4, 2443108, 2688348, 0, 0⟩,
  ⟨262, 4, 2688349, 2880493, 0, 0⟩,
  ⟨248, 3, 2880494, 3215741, 280679187125, 277949603885⟩,
  ⟨204, 0, 3215742, 3480227, 0, 0⟩]

private theorem hst_9_10 : statsWU 266 75 33 = (335529, 50733593, 16250623, 9185717491) := by decide +kernel
private theorem hpr_9_10 : checkProfile yB_lit yT_lit pB_9 pT_9 10 7 1 row_9_10 = true :=
  checkProfile_of_stats yStats_276 hst_9_10 (by decide +kernel)

private def row_9_11 : List AQInterval := [
  ⟨239, 5, 1382554, 1515352, 0, 0⟩,
  ⟨236, 4, 1515353, 1730977, 290222892302, 286540433558⟩,
  ⟨240, 4, 1730978, 1944535, 231886892302, 228227906506⟩,
  ⟨245, 4, 1944536, 2180359, 177542885509, 173883899713⟩,
  ⟨250, 4, 2180360, 2439986, 48638905925, 45097506980⟩,
  ⟨256, 4, 2439987, 2685292, 0, 0⟩,
  ⟨262, 4, 2685293, 2877410, 0, 0⟩,
  ⟨249, 3, 2877411, 3223535, 286471182001, 283722774049⟩,
  ⟨220, 1, 3223536, 3480227, 1239807722224, 1238414693536⟩]

private theorem hst_9_11 : statsWU 265 75 33 = (334067, 50344701, 16178220, 9082272219) := by decide +kernel
private theorem hpr_9_11 : checkProfile yB_lit yT_lit pB_9 pT_9 11 7 1 row_9_11 = true :=
  checkProfile_of_stats yStats_276 hst_9_11 (by decide +kernel)

private def row_9_12 : List AQInterval := [
  ⟨246, 5, 1510335, 1690768, 0, 0⟩,
  ⟨239, 4, 1690769, 1899364, 227854899108, 224219444202⟩,
  ⟨244, 4, 1899365, 2139763, 173406892302, 169771437396⟩,
  ⟨249, 4, 2139764, 2364836, 119062885509, 115427430603⟩,
  ⟨254, 4, 2364837, 2607570, 0, 0⟩,
  ⟨260, 4, 2607571, 2814932, 0, 0⟩,
  ⟨265, 4, 2814933, 2952887, 0, 0⟩,
  ⟨250, 3, 2952888, 3237117, 292319176884, 289551944220⟩,
  ⟨255, 3, 3237118, 3480227, 192903182001, 190192423473⟩]

private theorem hst_9_12 : statsWU 264 75 33 = (332605, 49957271, 16105817, 8979603269) := by decide +kernel
private theorem hpr_9_12 : checkProfile yB_lit yT_lit pB_9 pT_9 12 7 1 row_9_12 = true :=
  checkProfile_of_stats yStats_276 hst_9_12 (by decide +kernel)

private def row_9_13 : List AQInterval := [
  ⟨251, 5, 1638116, 1764579, 0, 0⟩,
  ⟨241, 4, 1764580, 1976866, 235382885509, 231700626343⟩,
  ⟨246, 4, 1976867, 2249549, 107086905925, 103521988966⟩,
  ⟨252, 4, 2249550, 2507525, 56534892302, 52946463767⟩,
  ⟨258, 4, 2507526, 2747598, 6350878730, 2738954714⟩,
  ⟨263, 4, 2747599, 2898166, 0, 0⟩,
  ⟨267, 4, 2898167, 2992059, 0, 0⟩,
  ⟨251, 3, 2992060, 3259739, 298231171775, 295445114399⟩,
  ⟨256, 3, 3259740, 3480227, 198751176884, 196021593644⟩]

private theorem hst_9_13 : statsWU 263 75 33 = (331143, 49571303, 16033414, 8877707717) := by decide +kernel
private theorem hpr_9_13 : checkProfile yB_lit yT_lit pB_9 pT_9 13 7 1 row_9_13 = true :=
  checkProfile_of_stats yStats_276 hst_9_13 (by decide +kernel)

private def row_9_14 : List AQInterval := [
  ⟨245, 4, 1765897, 2112696, 250038858490, 246263727955⟩,
  ⟨249, 4, 2112697, 2359106, 118710885509, 115075572239⟩,
  ⟨254, 4, 2359107, 2601591, 0, 0⟩,
  ⟨260, 4, 2601592, 2808941, 0, 0⟩,
  ⟨265, 4, 2808942, 2945070, 0, 0⟩,
  ⟨268, 4, 2945071, 3004154, 0, 0⟩,
  ⟨251, 3, 3004155, 3239628, 298231171775, 295445114399⟩,
  ⟨255, 3, 3239629, 3480227, 192903182001, 190192423473⟩]

private theorem hst_9_14 : statsWU 262 75 33 = (329681, 49186797, 15961011, 8776582639) := by decide +kernel
private theorem hpr_9_14 : checkProfile yB_lit yT_lit pB_9 pT_9 14 7 1 row_9_14 = true :=
  checkProfile_of_stats yStats_276 hst_9_14 (by decide +kernel)

private def row_9_15 : List AQInterval := [
  ⟨248, 4, 1893678, 2270603, 187798865219, 184070439155⟩,
  ⟨252, 4, 2270604, 2501708, 56302892302, 52714557118⟩,
  ⟨258, 4, 2501709, 2741874, 5998878730, 2387096350⟩,
  ⟨263, 4, 2741875, 2891412, 0, 0⟩,
  ⟨267, 4, 2891413, 2982577, 0, 0⟩,
  ⟨251, 3, 2982578, 3233270, 298231171775, 295445114399⟩,
  ⟨255, 3, 3233271, 3480227, 192903182001, 190192423473⟩]

private theorem hst_9_15 : statsWU 261 75 33 = (328219, 48803753, 15888608, 8676225111) := by decide +kernel
private theorem hpr_9_15 : checkProfile yB_lit yT_lit pB_9 pT_9 15 7 1 row_9_15 = true :=
  checkProfile_of_stats yStats_276 hst_9_15 (by decide +kernel)

private def row_9_16 : List AQInterval := [
  ⟨251, 4, 2021459, 2420548, 125558871966, 121877208315⟩,
  ⟨256, 4, 2420549, 2670290, 0, 0⟩,
  ⟨261, 4, 2670291, 2832413, 0, 0⟩,
  ⟨265, 4, 2832414, 2937134, 0, 0⟩,
  ⟨268, 4, 2937135, 2992321, 0, 0⟩,
  ⟨251, 3, 2992322, 3225719, 298223171775, 295437117618⟩,
  ⟨255, 3, 3225720, 3480227, 257423166675, 254637112518⟩]

private theorem hst_9_16 : statsWU 260 75 33 = (326757, 48422171, 15816205, 8576632209) := by decide +kernel
private theorem hpr_9_16 : checkProfile yB_lit yT_lit pB_9 pT_9 16 7 1 row_9_16 = true :=
  checkProfile_of_stats yStats_276 hst_9_16 (by decide +kernel)

private def row_9_17 : List AQInterval := [
  ⟨254, 4, 2149240, 2506857, 135606851780, 131856166331⟩,
  ⟨258, 4, 2506858, 2736390, 5326878730, 1715366746⟩,
  ⟨263, 4, 2736391, 2884608, 0, 0⟩,
  ⟨266, 4, 2884609, 2953901, 0, 0⟩,
  ⟨250, 3, 2953902, 3156190, 292311176884, 289543947439⟩,
  ⟨254, 3, 3156191, 3453103, 251439171775, 248671942330⟩,
  ⟨259, 3, 3453104, 3480227, 151967176884, 149256418356⟩]

private theorem hst_9_17 : statsWU 259 75 33 = (325295, 48042051, 15743802, 8477801009) := by decide +kernel
private theorem hpr_9_17 : checkProfile yB_lit yT_lit pB_9 pT_9 17 7 1 row_9_17 = true :=
  checkProfile_of_stats yStats_276 hst_9_17 (by decide +kernel)

private def row_9_18 : List AQInterval := [
  ⟨257, 4, 2277021, 2651327, 73550858490, 69846742314⟩,
  ⟨261, 4, 2651328, 2825810, 0, 0⟩,
  ⟨265, 4, 2825811, 2928938, 0, 0⟩,
  ⟨268, 4, 2928939, 2978868, 0, 0⟩,
  ⟨251, 3, 2978869, 3210931, 298151171775, 295365146589⟩,
  ⟨255, 3, 3210932, 3480227, 257351166675, 254565141489⟩]

private theorem hst_9_18 : statsWU 258 75 33 = (323833, 47663393, 15671399, 8379728587) := by decide +kernel
private theorem hpr_9_18 : checkProfile yB_lit yT_lit pB_9 pT_9 18 7 1 row_9_18 = true :=
  checkProfile_of_stats yStats_276 hst_9_18 (by decide +kernel)

private def row_9_19 : List AQInterval := [
  ⟨259, 4, 2404802, 2760703, 7854871966, 4220569462⟩,
  ⟨264, 4, 2760704, 2901387, 0, 0⟩,
  ⟨267, 4, 2901388, 2959934, 0, 0⟩,
  ⟨250, 3, 2959935, 3137407, 292239176884, 289471976410⟩,
  ⟨253, 3, 3137408, 3388494, 245503176884, 242754781808⟩,
  ⟨258, 3, 3388495, 3480227, 210567166675, 207799966201⟩]

private theorem hst_9_19 : statsWU 257 75 33 = (322371, 47286197, 15598996, 8282412019) := by decide +kernel
private theorem hpr_9_19 : checkProfile yB_lit yT_lit pB_9 pT_9 19 7 1 row_9_19 = true :=
  checkProfile_of_stats yStats_276 hst_9_19 (by decide +kernel)

private def row_9_20 : List AQInterval := [
  ⟨263, 4, 2532583, 2872797, 0, 0⟩,
  ⟨266, 4, 2872798, 2938570, 0, 0⟩,
  ⟨268, 4, 2938571, 2962095, 0, 0⟩,
  ⟨250, 3, 2962096, 3127975, 292151176884, 289384011819⟩,
  ⟨253, 3, 3127976, 3382470, 245455176884, 242706801122⟩,
  ⟨257, 3, 3382471, 3480227, 204583171775, 201834796013⟩]

private theorem hst_9_20 : statsWU 256 75 33 = (320909, 46910463, 15526593, 8185848381) := by decide +kernel
private theorem hpr_9_20 : checkProfile yB_lit yT_lit pB_9 pT_9 20 7 1 row_9_20 = true :=
  checkProfile_of_stats yStats_276 hst_9_20 (by decide +kernel)

private def row_9_21 : List AQInterval := [
  ⟨267, 4, 2660364, 2946470, 0, 0⟩,
  ⟨250, 3, 2946471, 3118215, 292015176884, 289248066542⟩,
  ⟨253, 3, 3118216, 3376419, 245367176884, 242618836531⟩,
  ⟨257, 3, 3376420, 3480227, 204495171775, 201746831422⟩]

private theorem hst_9_21 : statsWU 255 75 33 = (319447, 46536191, 15454190, 8090034749) := by decide +kernel
private theorem hpr_9_21 : checkProfile yB_lit yT_lit pB_9 pT_9 21 7 1 row_9_21 = true :=
  checkProfile_of_stats yStats_276 hst_9_21 (by decide +kernel)

private def row_9_22 : List AQInterval := [
  ⟨270, 4, 2788145, 2948877, 0, 0⟩,
  ⟨250, 3, 2948878, 3105302, 291823176884, 289056143798⟩,
  ⟨253, 3, 3105303, 3370461, 245231176884, 242482891254⟩,
  ⟨257, 3, 3370462, 3480227, 204359171775, 201610886145⟩]

private theorem hst_9_22 : statsWU 254 75 33 = (317985, 46163381, 15381787, 7994968199) := by decide +kernel
private theorem hpr_9_22 : checkProfile yB_lit yT_lit pB_9 pT_9 22 7 1 row_9_22 = true :=
  checkProfile_of_stats yStats_276 hst_9_22 (by decide +kernel)

private def row_9_23 : List AQInterval := [
  ⟨274, 4, 2915926, 2971988, 0, 0⟩,
  ⟨251, 3, 2971989, 3169823, 297127171775, 294341558621⟩,
  ⟨254, 3, 3169824, 3421180, 250687171775, 247920244916⟩,
  ⟨258, 3, 3421181, 3480227, 146039182001, 143347280375⟩]

private theorem hst_9_23 : statsWU 253 75 33 = (316523, 45792033, 15309384, 7900645807) := by decide +kernel
private theorem hpr_9_23 : checkProfile yB_lit yT_lit pB_9 pT_9 23 7 1 row_9_23 = true :=
  checkProfile_of_stats yStats_276 hst_9_23 (by decide +kernel)

private def row_9_24 : List AQInterval := [
  ⟨253, 3, 3043707, 3278760, 307559161585, 304736549245⟩,
  ⟨256, 3, 3278761, 3480227, 198255176884, 195525793222⟩]

private theorem hst_9_24 : statsWU 252 75 33 = (315061, 45422147, 15236981, 7807064649) := by decide +kernel
private theorem hpr_9_24 : checkProfile yB_lit yT_lit pB_9 pT_9 24 7 1 row_9_24 = true :=
  checkProfile_of_stats yStats_276 hst_9_24 (by decide +kernel)

private def row_9_25 : List AQInterval := [
  ⟨255, 3, 3171488, 3462297, 255359166675, 252573943020⟩,
  ⟨259, 3, 3462298, 3480227, 151471176884, 148760617934⟩]

private theorem hst_9_25 : statsWU 251 75 33 = (313599, 45053723, 15164578, 7714221801) := by decide +kernel
private theorem hpr_9_25 : checkProfile yB_lit yT_lit pB_9 pT_9 25 7 1 row_9_25 = true :=
  checkProfile_of_stats yStats_276 hst_9_25 (by decide +kernel)

private def group9 : List (ℕ × List AQInterval) := [(6, row_9_6), (7, row_9_7), (8, row_9_8), (9, row_9_9), (10, row_9_10), (11, row_9_11), (12, row_9_12), (13, row_9_13), (14, row_9_14), (15, row_9_15), (16, row_9_16), (17, row_9_17), (18, row_9_18), (19, row_9_19), (20, row_9_20), (21, row_9_21), (22, row_9_22), (23, row_9_23), (24, row_9_24), (25, row_9_25)]

theorem group9_ok : checkGroup 7 1 group9 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_9
  unfold group9
  refine checkGroup_go_cons rfl hpr_9_6 ?_
  refine checkGroup_go_cons rfl hpr_9_7 ?_
  refine checkGroup_go_cons rfl hpr_9_8 ?_
  refine checkGroup_go_cons rfl hpr_9_9 ?_
  refine checkGroup_go_cons rfl hpr_9_10 ?_
  refine checkGroup_go_cons rfl hpr_9_11 ?_
  refine checkGroup_go_cons rfl hpr_9_12 ?_
  refine checkGroup_go_cons rfl hpr_9_13 ?_
  refine checkGroup_go_cons rfl hpr_9_14 ?_
  refine checkGroup_go_cons rfl hpr_9_15 ?_
  refine checkGroup_go_cons rfl hpr_9_16 ?_
  refine checkGroup_go_cons rfl hpr_9_17 ?_
  refine checkGroup_go_cons rfl hpr_9_18 ?_
  refine checkGroup_go_cons rfl hpr_9_19 ?_
  refine checkGroup_go_cons rfl hpr_9_20 ?_
  refine checkGroup_go_cons rfl hpr_9_21 ?_
  refine checkGroup_go_cons rfl hpr_9_22 ?_
  refine checkGroup_go_cons rfl hpr_9_23 ?_
  refine checkGroup_go_cons rfl hpr_9_24 ?_
  refine checkGroup_go_cons rfl hpr_9_25 ?_
  exact checkGroup_go_nil

private def pB_10 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1451)) (.node (.leaf 2933) (.leaf 4456))) (.node (.node (.leaf 7416) (.leaf 10445)) (.node (.leaf 13544) (.leaf 18072)))) (.node (.node (.node (.leaf 22696) (.leaf 27424)) (.node (.leaf 33563) (.leaf 39829))) (.node (.node (.leaf 46224) (.leaf 54015)) (.node (.leaf 61956) (.leaf 70053))))) (.node (.node (.node (.node (.leaf 79524) (.leaf 89169)) (.node (.leaf 98991) (.leaf 110165))) (.node (.node (.leaf 121532) (.leaf 133096)) (.node (.leaf 145986) (.leaf 159086)))) (.node (.node (.node (.leaf 172400) (.leaf 187011)) (.node (.leaf 201846) (.leaf 216909))) (.node (.node (.leaf 233237) (.leaf 249800)) (.node (.leaf 266602) (.leaf 284634)))))) (.node (.node (.node (.node (.node (.leaf 302909) (.leaf 321431)) (.node (.leaf 341146) (.leaf 361110))) (.node (.node (.leaf 381329) (.leaf 402702)) (.node (.leaf 424331) (.leaf 446220)))) (.node (.node (.node (.leaf 469226) (.leaf 492491)) (.node (.leaf 516024) (.leaf 540632))) (.node (.node (.leaf 565506) (.leaf 590650)) (.node (.leaf 616832) (.leaf 643280))))) (.node (.node (.node (.node (.leaf 670006) (.leaf 697725)) (.node (.leaf 725717) (.leaf 753986))) (.node (.node (.leaf 783211) (.leaf 812706)) (.node (.leaf 842486) (.leaf 873174)))) (.node (.node (.node (.leaf 904139) (.leaf 935386)) (.node (.leaf 967504) (.leaf 999895))) (.node (.node (.leaf 1032576) (.leaf 1066080)) (.node (.leaf 1099864) (.leaf 1133935))))))) (.node (.node (.node (.node (.node (.node (.leaf 1168792) (.leaf 1203925)) (.node (.leaf 1239353) (.leaf 1275519))) (.node (.node (.leaf 1311968) (.leaf 1348709)) (.node (.leaf 1386151) (.leaf 1423872)))) (.node (.node (.node (.leaf 1461893) (.leaf 1500567)) (.node (.leaf 1539527) (.leaf 1578784))) (.node (.node (.leaf 1618657) (.leaf 1658812)) (.node (.leaf 1699272) (.leaf 1740300))))) (.node (.node (.node (.node (.leaf 1781617) (.leaf 1823236)) (.node (.leaf 1865386) (.leaf 1907821))) (.node (.node (.leaf 1950566) (.leaf 1993794)) (.node (.leaf 2037314) (.leaf 2081141)))) (.node (.node (.node (.leaf 2125414) (.leaf 2169975)) (.node (.leaf 2214851) (.leaf 2260125))) (.node (.node (.leaf 2305694) (.leaf 2351575)) (.node (.leaf 2397817) (.leaf 2444350)))))) (.node (.node (.node (.node (.node (.leaf 2491203) (.leaf 2538369)) (.node (.leaf 2585833) (.leaf 2633614))) (.node (.node (.leaf 2681671) (.leaf 2730023)) (.node (.leaf 2778656) (.leaf 2827562)))) (.node (.node (.node (.leaf 2876727) (.leaf 2926171)) (.node (.leaf 2975852) (.leaf 3025790))) (.node (.node (.leaf 3075972) (.leaf 3126389)) (.node (.leaf 3177028) (.leaf 3227910))))) (.node (.node (.node (.node (.leaf 3278992) (.leaf 3330295)) (.node (.leaf 3381807) (.leaf 3433518))) (.node (.node (.leaf 3485416) (.leaf 3537523)) (.node (.leaf 3589795) (.leaf 3642254)))) (.node (.node (.node (.leaf 3694889) (.leaf 3747689)) (.node (.leaf 3800644) (.leaf 3853744))) (.node (.node (.leaf 3906979) (.leaf 3960340)) (.node (.leaf 4013818) (.leaf 4067404)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4121090) (.leaf 4174868)) (.node (.leaf 4228730) (.leaf 4282669))) (.node (.node (.leaf 4336678) (.leaf 4390750)) (.node (.leaf 4444879) (.leaf 4499059)))) (.node (.node (.node (.leaf 4553284) (.leaf 4607549)) (.node (.leaf 4661849) (.leaf 4716179))) (.node (.node (.leaf 4770535) (.leaf 4824913)) (.node (.leaf 4879309) (.leaf 4933720))))) (.node (.node (.node (.node (.leaf 4988143) (.leaf 5042575)) (.node (.leaf 5097014) (.leaf 5151458))) (.node (.node (.leaf 5205905) (.leaf 5260354)) (.node (.leaf 5314804) (.leaf 5369254)))) (.node (.node (.node (.leaf 5423704) (.leaf 5478154)) (.node (.leaf 5532604) (.leaf 5587054))) (.node (.node (.leaf 5641504) (.leaf 5695954)) (.node (.leaf 5750404) (.leaf 5804854)))))) (.node (.node (.node (.node (.node (.leaf 5859304) (.leaf 5913754)) (.node (.leaf 5968204) (.leaf 6022654))) (.node (.node (.leaf 6077104) (.leaf 6131554)) (.node (.leaf 6186004) (.leaf 6240454)))) (.node (.node (.node (.leaf 6294904) (.leaf 6349354)) (.node (.leaf 6403804) (.leaf 6458254))) (.node (.node (.leaf 6512704) (.leaf 6567154)) (.node (.leaf 6621604) (.leaf 6676054))))) (.node (.node (.node (.node (.leaf 6730504) (.leaf 6784954)) (.node (.leaf 6839404) (.leaf 6893854))) (.node (.node (.leaf 6948304) (.leaf 7002754)) (.node (.leaf 7057204) (.leaf 7111654)))) (.node (.node (.node (.leaf 7166104) (.leaf 7220554)) (.node (.leaf 7275004) (.leaf 7329454))) (.node (.node (.leaf 7383904) (.leaf 7438354)) (.node (.leaf 7492804) (.leaf 7547254))))))) (.node (.node (.node (.node (.node (.node (.leaf 7601704) (.leaf 7656154)) (.node (.leaf 7710604) (.leaf 7765054))) (.node (.node (.leaf 7819504) (.leaf 7873954)) (.node (.leaf 7928404) (.leaf 7982854)))) (.node (.node (.node (.leaf 8037304) (.leaf 8091754)) (.node (.leaf 8146204) (.leaf 8200654))) (.node (.node (.leaf 8255104) (.leaf 8309554)) (.node (.leaf 8364004) (.leaf 8418454))))) (.node (.node (.node (.node (.leaf 8472904) (.leaf 8527354)) (.node (.leaf 8581804) (.leaf 8636254))) (.node (.node (.leaf 8690704) (.leaf 8745154)) (.node (.leaf 8799604) (.leaf 8854054)))) (.node (.node (.node (.leaf 8908504) (.leaf 8962954)) (.node (.leaf 9017404) (.leaf 9071854))) (.node (.node (.leaf 9126304) (.leaf 9180754)) (.node (.leaf 9235204) (.leaf 9289654)))))) (.node (.node (.node (.node (.node (.leaf 9344104) (.leaf 9398554)) (.node (.leaf 9453004) (.leaf 9507454))) (.node (.node (.leaf 9561904) (.leaf 9616354)) (.node (.leaf 9670804) (.leaf 9725254)))) (.node (.node (.node (.leaf 9779704) (.leaf 9834154)) (.node (.leaf 9888604) (.leaf 9943054))) (.node (.node (.leaf 9997504) (.leaf 10051954)) (.node (.leaf 10106404) (.leaf 10160854))))) (.node (.node (.node (.node (.leaf 10215304) (.leaf 10269754)) (.node (.leaf 10324204) (.leaf 10378654))) (.node (.node (.leaf 10433104) (.leaf 10487554)) (.node (.leaf 10542004) (.leaf 10596454)))) (.node (.node (.node (.leaf 10650904) (.leaf 10705354)) (.node (.leaf 10759804) (.leaf 10814254))) (.node (.node (.leaf 10868704) (.leaf 10923154)) (.node (.leaf 10977604) (.leaf 11032054))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 11086504) (.leaf 11140954)) (.node (.leaf 11195404) (.leaf 11249854))) (.node (.node (.leaf 11304304) (.leaf 11358754)) (.node (.leaf 11413204) (.leaf 11467654)))) (.node (.node (.node (.leaf 11522104) (.leaf 11576554)) (.node (.leaf 11631004) (.leaf 11685454))) (.node (.node (.leaf 11739904) (.leaf 11794354)) (.node (.leaf 11848804) (.leaf 11903254))))) (.node (.node (.node (.node (.leaf 11957704) (.leaf 12012154)) (.node (.leaf 12066604) (.leaf 12121054))) (.node (.node (.leaf 12175504) (.leaf 12229954)) (.node (.leaf 12284404) (.leaf 12338854)))) (.node (.node (.node (.leaf 12393304) (.leaf 12447754)) (.node (.leaf 12502204) (.leaf 12556654))) (.node (.node (.leaf 12611104) (.leaf 12665554)) (.node (.leaf 12720004) (.leaf 12774454)))))) (.node (.node (.node (.node (.node (.leaf 12828904) (.leaf 12883354)) (.node (.leaf 12937804) (.leaf 12992254))) (.node (.node (.leaf 13046704) (.leaf 13101154)) (.node (.leaf 13155604) (.leaf 13210054)))) (.node (.node (.node (.leaf 13264504) (.leaf 13318954)) (.node (.leaf 13373404) (.leaf 13427854))) (.node (.node (.leaf 13482304) (.leaf 13536754)) (.node (.leaf 13591204) (.leaf 13645654))))) (.node (.node (.node (.node (.leaf 13700104) (.leaf 13754554)) (.node (.leaf 13809004) (.leaf 13863454))) (.node (.node (.leaf 13917904) (.leaf 13972354)) (.node (.leaf 14026804) (.leaf 14081254)))) (.node (.node (.node (.leaf 14135704) (.leaf 14190154)) (.node (.leaf 14244604) (.leaf 14299054))) (.node (.node (.leaf 14353504) (.leaf 14407954)) (.node (.leaf 14462404) (.leaf 14516854))))))) (.node (.node (.node (.node (.node (.node (.leaf 14571304) (.leaf 14625754)) (.node (.leaf 14680204) (.leaf 14734654))) (.node (.node (.leaf 14789104) (.leaf 14843554)) (.node (.leaf 14898004) (.leaf 14952454)))) (.node (.node (.node (.leaf 15006904) (.leaf 15061354)) (.node (.leaf 15115804) (.leaf 15170254))) (.node (.node (.leaf 15224704) (.leaf 15279154)) (.node (.leaf 15333604) (.leaf 15388054))))) (.node (.node (.node (.node (.leaf 15442504) (.leaf 15496954)) (.node (.leaf 15551404) (.leaf 15605854))) (.node (.node (.leaf 15660304) (.leaf 15714754)) (.node (.leaf 15769204) (.leaf 15823654)))) (.node (.node (.node (.leaf 15878104) (.leaf 15932554)) (.node (.leaf 15987004) (.leaf 16041454))) (.node (.node (.leaf 16095904) (.leaf 16150354)) (.node (.leaf 16204804) (.leaf 16259254)))))) (.node (.node (.node (.node (.node (.leaf 16313704) (.leaf 16368154)) (.node (.leaf 16422604) (.leaf 16477054))) (.node (.node (.leaf 16531504) (.leaf 16585954)) (.node (.leaf 16640404) (.leaf 16694854)))) (.node (.node (.node (.leaf 16749304) (.leaf 16803754)) (.node (.leaf 16858204) (.leaf 16912654))) (.node (.node (.leaf 16967104) (.leaf 17021554)) (.node (.leaf 17076004) (.leaf 17130454))))) (.node (.node (.node (.node (.leaf 17184904) (.leaf 17239354)) (.node (.leaf 17293804) (.leaf 17348254))) (.node (.node (.leaf 17402704) (.leaf 17457154)) (.node (.leaf 17511604) (.leaf 17566054)))) (.node (.node (.node (.leaf 17620504) (.leaf 17674954)) (.node (.leaf 17729404) (.leaf 17783854))) (.node (.node (.leaf 17838304) (.leaf 17892754)) (.node (.leaf 17947204) (.leaf 18001654)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18056104) (.leaf 18110554)) (.node (.leaf 18165004) (.leaf 18219454))) (.node (.node (.leaf 18273904) (.leaf 18328354)) (.node (.leaf 18382804) (.leaf 18437254)))) (.node (.node (.node (.leaf 18491704) (.leaf 18546154)) (.node (.leaf 18600604) (.leaf 18655054))) (.node (.node (.leaf 18709504) (.leaf 18763954)) (.node (.leaf 18818404) (.leaf 18872854))))) (.node (.node (.node (.node (.leaf 18927304) (.leaf 18981754)) (.node (.leaf 19036204) (.leaf 19090654))) (.node (.node (.leaf 19145104) (.leaf 19199554)) (.node (.leaf 19254004) (.leaf 19308454)))) (.node (.node (.node (.leaf 19362904) (.leaf 19417354)) (.node (.leaf 19471804) (.leaf 19526254))) (.node (.node (.leaf 19580704) (.leaf 19635154)) (.node (.leaf 19689604) (.leaf 19744054)))))) (.node (.node (.node (.node (.node (.leaf 19798504) (.leaf 19852954)) (.node (.leaf 19907404) (.leaf 19961854))) (.node (.node (.leaf 20016304) (.leaf 20070754)) (.node (.leaf 20125204) (.leaf 20179654)))) (.node (.node (.node (.leaf 20234104) (.leaf 20288554)) (.node (.leaf 20343004) (.leaf 20397454))) (.node (.node (.leaf 20451904) (.leaf 20506354)) (.node (.leaf 20560804) (.leaf 20615254))))) (.node (.node (.node (.node (.leaf 20669704) (.leaf 20724154)) (.node (.leaf 20778604) (.leaf 20833054))) (.node (.node (.leaf 20887504) (.leaf 20941954)) (.node (.leaf 20996404) (.leaf 21050854)))) (.node (.node (.node (.leaf 21105304) (.leaf 21159754)) (.node (.leaf 21214204) (.leaf 21268654))) (.node (.node (.leaf 21323104) (.leaf 21377554)) (.node (.leaf 21432004) (.leaf 21486454))))))) (.node (.node (.node (.node (.node (.node (.leaf 21540904) (.leaf 21595354)) (.node (.leaf 21649804) (.leaf 21704254))) (.node (.node (.leaf 21758704) (.leaf 21813154)) (.node (.leaf 21867604) (.leaf 21922054)))) (.node (.node (.node (.leaf 21976504) (.leaf 22030954)) (.node (.leaf 22085404) (.leaf 22139854))) (.node (.node (.leaf 22194304) (.leaf 22248754)) (.node (.leaf 22303204) (.leaf 22357654))))) (.node (.node (.node (.node (.leaf 22412104) (.leaf 22466554)) (.node (.leaf 22521004) (.leaf 22575454))) (.node (.node (.leaf 22629904) (.leaf 22684354)) (.node (.leaf 22738804) (.leaf 22793254)))) (.node (.node (.node (.leaf 22847704) (.leaf 22902154)) (.node (.leaf 22956604) (.leaf 23011054))) (.node (.node (.leaf 23065504) (.leaf 23119954)) (.node (.leaf 23174404) (.leaf 23228854)))))) (.node (.node (.node (.node (.node (.leaf 23283304) (.leaf 23337754)) (.node (.leaf 23392204) (.leaf 23446654))) (.node (.node (.leaf 23501104) (.leaf 23555554)) (.node (.leaf 23610004) (.leaf 23664454)))) (.node (.node (.node (.leaf 23718904) (.leaf 23773354)) (.node (.leaf 23827804) (.leaf 23882254))) (.node (.node (.leaf 23936704) (.leaf 23991154)) (.node (.leaf 24045604) (.leaf 24100054))))) (.node (.node (.node (.node (.leaf 24154504) (.leaf 24208954)) (.node (.leaf 24263404) (.leaf 24317854))) (.node (.node (.leaf 24372304) (.leaf 24426754)) (.node (.leaf 24481204) (.leaf 24535654)))) (.node (.node (.node (.leaf 24590104) (.leaf 24644554)) (.node (.leaf 24699004) (.leaf 24753454))) (.node (.node (.leaf 24807904) (.leaf 24862354)) (.node (.leaf 24916804) (.leaf 24971254))))))))))
private def pT_10 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27336))) (.node (.node (.leaf 30373) (.leaf 33654)) (.node (.leaf 37189) (.leaf 40991)))) (.node (.node (.node (.leaf 45070) (.leaf 49440)) (.node (.leaf 54110) (.leaf 59095))) (.node (.node (.leaf 64404) (.leaf 70052)) (.node (.leaf 76048) (.leaf 82408))))) (.node (.node (.node (.node (.leaf 89140) (.leaf 96261)) (.node (.leaf 103779) (.leaf 111711))) (.node (.node (.leaf 120065) (.leaf 128859)) (.node (.leaf 138100) (.leaf 147807)))) (.node (.node (.node (.leaf 157987) (.leaf 168658)) (.node (.leaf 179828) (.leaf 191515))) (.node (.node (.leaf 203726) (.leaf 216480)) (.node (.leaf 229784) (.leaf 243656))))))) (.node (.node (.node (.node (.node (.node (.leaf 258104) (.leaf 273146)) (.node (.leaf 288789) (.leaf 305052))) (.node (.node (.leaf 321942) (.leaf 339477)) (.node (.leaf 357665) (.leaf 376524)))) (.node (.node (.node (.leaf 396061) (.leaf 416295)) (.node (.leaf 437233) (.leaf 458893))) (.node (.node (.leaf 481283) (.leaf 504421)) (.node (.leaf 528314) (.leaf 552981))))) (.node (.node (.node (.node (.leaf 578429) (.leaf 604676)) (.node (.leaf 631730) (.leaf 659609))) (.node (.node (.leaf 688320) (.leaf 717882)) (.node (.leaf 748302) (.leaf 779598)))) (.node (.node (.node (.leaf 811778) (.leaf 844860)) (.node (.leaf 878851) (.leaf 913770))) (.node (.node (.leaf 949624) (.leaf 986431)) (.node (.leaf 1024199) (.leaf 1062946)))))) (.node (.node (.node (.node (.node (.leaf 1102679) (.leaf 1143417)) (.node (.leaf 1185167) (.leaf 1227947))) (.node (.node (.leaf 1271765) (.leaf 1316638)) (.node (.leaf 1362574) (.leaf 1409590)))) (.node (.node (.node (.leaf 1457694) (.leaf 1506902)) (.node (.leaf 1557223) (.leaf 1608672))) (.node (.node (.leaf 1661258) (.leaf 1714996)) (.node (.leaf 1769895) (.leaf 1825969))))) (.node (.node (.node (.node (.leaf 1883228) (.leaf 1941685)) (.node (.leaf 2001350) (.leaf 2062236))) (.node (.node (.leaf 2124353) (.leaf 2187713)) (.node (.leaf 2252327) (.leaf 2318206)))) (.node (.node (.node (.leaf 2385361) (.leaf 2453803)) (.node (.leaf 2523542) (.leaf 2594588))) (.node (.node (.leaf 2666951) (.leaf 2740640)) (.node (.leaf 2815664) (.leaf 2892032)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2969752) (.leaf 3048832)) (.node (.leaf 3129280) (.leaf 3211103))) (.node (.node (.leaf 3294308) (.leaf 3378902)) (.node (.leaf 3464891) (.leaf 3552281)))) (.node (.node (.node (.leaf 3641078) (.leaf 3731287)) (.node (.leaf 3822913) (.leaf 3915961))) (.node (.node (.leaf 4010435) (.leaf 4106339)) (.node (.leaf 4203677) (.leaf 4302452))))) (.node (.node (.node (.node (.leaf 4402667) (.leaf 4504325)) (.node (.leaf 4607428) (.leaf 4711978))) (.node (.node (.leaf 4817977) (.leaf 4925426)) (.node (.leaf 5034326) (.leaf 5144678)))) (.node (.node (.node (.leaf 5256482) (.leaf 5369738)) (.node (.leaf 5484446) (.leaf 5600606))) (.node (.node (.leaf 5718218) (.leaf 5837282)) (.node (.leaf 5957798) (.leaf 6079766)))))) (.node (.node (.node (.node (.node (.leaf 6203186) (.leaf 6328058)) (.node (.leaf 6454382) (.leaf 6582158))) (.node (.node (.leaf 6711386) (.leaf 6842066)) (.node (.leaf 6974198) (.leaf 7107782)))) (.node (.node (.node (.leaf 7242818) (.leaf 7379306)) (.node (.leaf 7517246) (.leaf 7656638))) (.node (.node (.leaf 7797482) (.leaf 7939778)) (.node (.leaf 8083526) (.leaf 8228726))))) (.node (.node (.node (.node (.leaf 8375378) (.leaf 8523482)) (.node (.leaf 8673038) (.leaf 8824046))) (.node (.node (.leaf 8976506) (.leaf 9130418)) (.node (.leaf 9285782) (.leaf 9442598)))) (.node (.node (.node (.leaf 9600866) (.leaf 9760586)) (.node (.leaf 9921758) (.leaf 10084382))) (.node (.node (.leaf 10248458) (.leaf 10413986)) (.node (.leaf 10580966) (.leaf 10749398))))))) (.node (.node (.node (.node (.node (.node (.leaf 10919282) (.leaf 11090618)) (.node (.leaf 11263406) (.leaf 11437646))) (.node (.node (.leaf 11613338) (.leaf 11790482)) (.node (.leaf 11969078) (.leaf 12149126)))) (.node (.node (.node (.leaf 12330626) (.leaf 12513578)) (.node (.leaf 12697982) (.leaf 12883838))) (.node (.node (.leaf 13071146) (.leaf 13259906)) (.node (.leaf 13450118) (.leaf 13641782))))) (.node (.node (.node (.node (.leaf 13834898) (.leaf 14029466)) (.node (.leaf 14225486) (.leaf 14422958))) (.node (.node (.leaf 14621882) (.leaf 14822258)) (.node (.leaf 15024086) (.leaf 15227366)))) (.node (.node (.node (.leaf 15432098) (.leaf 15638282)) (.node (.leaf 15845918) (.leaf 16055006))) (.node (.node (.leaf 16265546) (.leaf 16477538)) (.node (.leaf 16690982) (.leaf 16905878)))))) (.node (.node (.node (.node (.node (.leaf 17122226) (.leaf 17340026)) (.node (.leaf 17559278) (.leaf 17779982))) (.node (.node (.leaf 18002138) (.leaf 18225746)) (.node (.leaf 18450806) (.leaf 18677318)))) (.node (.node (.node (.leaf 18905282) (.leaf 19134698)) (.node (.leaf 19365566) (.leaf 19597886))) (.node (.node (.leaf 19831658) (.leaf 20066882)) (.node (.leaf 20303558) (.leaf 20541686))))) (.node (.node (.node (.node (.leaf 20781266) (.leaf 21022298)) (.node (.leaf 21264782) (.leaf 21508718))) (.node (.node (.leaf 21754106) (.leaf 22000946)) (.node (.leaf 22249238) (.leaf 22498982)))) (.node (.node (.node (.leaf 22750178) (.leaf 23002826)) (.node (.leaf 23256926) (.leaf 23512478))) (.node (.node (.leaf 23769482) (.leaf 24027938)) (.node (.leaf 24287846) (.leaf 24549206))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24812018) (.leaf 25076282)) (.node (.leaf 25341998) (.leaf 25609166))) (.node (.node (.leaf 25877786) (.leaf 26147858)) (.node (.leaf 26419382) (.leaf 26692358)))) (.node (.node (.node (.leaf 26966786) (.leaf 27242666)) (.node (.leaf 27519998) (.leaf 27798782))) (.node (.node (.leaf 28079018) (.leaf 28360706)) (.node (.leaf 28643846) (.leaf 28928438))))) (.node (.node (.node (.node (.leaf 29214482) (.leaf 29501978)) (.node (.leaf 29790926) (.leaf 30081326))) (.node (.node (.leaf 30373178) (.leaf 30666482)) (.node (.leaf 30961238) (.leaf 31257446)))) (.node (.node (.node (.leaf 31555106) (.leaf 31854218)) (.node (.leaf 32154782) (.leaf 32456798))) (.node (.node (.leaf 32760266) (.leaf 33065186)) (.node (.leaf 33371558) (.leaf 33679382)))))) (.node (.node (.node (.node (.node (.leaf 33988658) (.leaf 34299386)) (.node (.leaf 34611566) (.leaf 34925198))) (.node (.node (.leaf 35240282) (.leaf 35556818)) (.node (.leaf 35874806) (.leaf 36194246)))) (.node (.node (.node (.leaf 36515138) (.leaf 36837482)) (.node (.leaf 37161278) (.leaf 37486526))) (.node (.node (.leaf 37813226) (.leaf 38141378)) (.node (.leaf 38470982) (.leaf 38802038))))) (.node (.node (.node (.node (.leaf 39134546) (.leaf 39468506)) (.node (.leaf 39803918) (.leaf 40140782))) (.node (.node (.leaf 40479098) (.leaf 40818866)) (.node (.leaf 41160086) (.leaf 41502758)))) (.node (.node (.node (.leaf 41846882) (.leaf 42192458)) (.node (.leaf 42539486) (.leaf 42887966))) (.node (.node (.leaf 43237898) (.leaf 43589282)) (.node (.leaf 43942118) (.leaf 44296406))))))) (.node (.node (.node (.node (.node (.node (.leaf 44652146) (.leaf 45009338)) (.node (.leaf 45367982) (.leaf 45728078))) (.node (.node (.leaf 46089626) (.leaf 46452626)) (.node (.leaf 46817078) (.leaf 47182982)))) (.node (.node (.node (.leaf 47550338) (.leaf 47919146)) (.node (.leaf 48289406) (.leaf 48661118))) (.node (.node (.leaf 49034282) (.leaf 49408898)) (.node (.leaf 49784966) (.leaf 50162486))))) (.node (.node (.node (.node (.leaf 50541458) (.leaf 50921882)) (.node (.leaf 51303758) (.leaf 51687086))) (.node (.node (.leaf 52071866) (.leaf 52458098)) (.node (.leaf 52845782) (.leaf 53234918)))) (.node (.node (.node (.leaf 53625506) (.leaf 54017546)) (.node (.leaf 54411038) (.leaf 54805982))) (.node (.node (.leaf 55202378) (.leaf 55600226)) (.node (.leaf 55999526) (.leaf 56400278)))))) (.node (.node (.node (.node (.node (.leaf 56802482) (.leaf 57206138)) (.node (.leaf 57611246) (.leaf 58017806))) (.node (.node (.leaf 58425818) (.leaf 58835282)) (.node (.leaf 59246198) (.leaf 59658566)))) (.node (.node (.node (.leaf 60072386) (.leaf 60487658)) (.node (.leaf 60904382) (.leaf 61322558))) (.node (.node (.leaf 61742186) (.leaf 62163266)) (.node (.leaf 62585798) (.leaf 63009782))))) (.node (.node (.node (.node (.leaf 63435218) (.leaf 63862106)) (.node (.leaf 64290446) (.leaf 64720238))) (.node (.node (.leaf 65151482) (.leaf 65584178)) (.node (.leaf 66018326) (.leaf 66453926)))) (.node (.node (.node (.leaf 66890978) (.leaf 67329482)) (.node (.leaf 67769438) (.leaf 68210846))) (.node (.node (.leaf 68653706) (.leaf 69098018)) (.node (.leaf 69543782) (.leaf 69990998)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 70439666) (.leaf 70889786)) (.node (.leaf 71341358) (.leaf 71794382))) (.node (.node (.leaf 72248858) (.leaf 72704786)) (.node (.leaf 73162166) (.leaf 73620998)))) (.node (.node (.node (.leaf 74081282) (.leaf 74543018)) (.node (.leaf 75006206) (.leaf 75470846))) (.node (.node (.leaf 75936938) (.leaf 76404482)) (.node (.leaf 76873478) (.leaf 77343926))))) (.node (.node (.node (.node (.leaf 77815826) (.leaf 78289178)) (.node (.leaf 78763982) (.leaf 79240238))) (.node (.node (.leaf 79717946) (.leaf 80197106)) (.node (.leaf 80677718) (.leaf 81159782)))) (.node (.node (.node (.leaf 81643298) (.leaf 82128266)) (.node (.leaf 82614686) (.leaf 83102558))) (.node (.node (.leaf 83591882) (.leaf 84082658)) (.node (.leaf 84574886) (.leaf 85068566)))))) (.node (.node (.node (.node (.node (.leaf 85563698) (.leaf 86060282)) (.node (.leaf 86558318) (.leaf 87057806))) (.node (.node (.leaf 87558746) (.leaf 88061138)) (.node (.leaf 88564982) (.leaf 89070278)))) (.node (.node (.node (.leaf 89577026) (.leaf 90085226)) (.node (.leaf 90594878) (.leaf 91105982))) (.node (.node (.leaf 91618538) (.leaf 92132546)) (.node (.leaf 92648006) (.leaf 93164918))))) (.node (.node (.node (.node (.leaf 93683282) (.leaf 94203098)) (.node (.leaf 94724366) (.leaf 95247086))) (.node (.node (.leaf 95771258) (.leaf 96296882)) (.node (.leaf 96823958) (.leaf 97352486)))) (.node (.node (.node (.leaf 97882466) (.leaf 98413898)) (.node (.leaf 98946782) (.leaf 99481118))) (.node (.node (.leaf 100016906) (.leaf 100554146)) (.node (.leaf 101092838) (.leaf 101632982))))))) (.node (.node (.node (.node (.node (.node (.leaf 102174578) (.leaf 102717626)) (.node (.leaf 103262126) (.leaf 103808078))) (.node (.node (.leaf 104355482) (.leaf 104904338)) (.node (.leaf 105454646) (.leaf 106006406)))) (.node (.node (.node (.leaf 106559618) (.leaf 107114282)) (.node (.leaf 107670398) (.leaf 108227966))) (.node (.node (.leaf 108786986) (.leaf 109347458)) (.node (.leaf 109909382) (.leaf 110472758))))) (.node (.node (.node (.node (.leaf 111037586) (.leaf 111603866)) (.node (.leaf 112171598) (.leaf 112740782))) (.node (.node (.leaf 113311418) (.leaf 113883506)) (.node (.leaf 114457046) (.leaf 115032038)))) (.node (.node (.node (.leaf 115608482) (.leaf 116186378)) (.node (.leaf 116765726) (.leaf 117346526))) (.node (.node (.leaf 117928778) (.leaf 118512482)) (.node (.leaf 119097638) (.leaf 119684246)))))) (.node (.node (.node (.node (.node (.leaf 120272306) (.leaf 120861818)) (.node (.leaf 121452782) (.leaf 122045198))) (.node (.node (.leaf 122639066) (.leaf 123234386)) (.node (.leaf 123831158) (.leaf 124429382)))) (.node (.node (.node (.leaf 125029058) (.leaf 125630186)) (.node (.leaf 126232766) (.leaf 126836798))) (.node (.node (.leaf 127442282) (.leaf 128049218)) (.node (.leaf 128657606) (.leaf 129267446))))) (.node (.node (.node (.node (.leaf 129878738) (.leaf 130491482)) (.node (.leaf 131105678) (.leaf 131721326))) (.node (.node (.leaf 132338426) (.leaf 132956978)) (.node (.leaf 133576982) (.leaf 134198438)))) (.node (.node (.node (.leaf 134821346) (.leaf 135445706)) (.node (.leaf 136071518) (.leaf 136698782))) (.node (.node (.leaf 137327498) (.leaf 137957666)) (.node (.leaf 138589286) (.leaf 139222358))))))))))

private theorem hpT_10 : buildWUTables (W_BIG - 7) (U_BIG - 2) = (pB_10, pT_10) := by decide +kernel

private def row_10_5 : List AQInterval := [
  ⟨225, 5, 615868, 1007309, 188198568925, 183516211525⟩,
  ⟨230, 5, 1007310, 1222265, 40366611136, 35879614846⟩,
  ⟨236, 5, 1222266, 1405053, 0, 0⟩,
  ⟨241, 5, 1405054, 1528907, 0, 0⟩,
  ⟨233, 4, 1528908, 1660637, 217294912752, 213707626962⟩,
  ⟨239, 4, 1660638, 1946783, 166222899108, 162612243378⟩,
  ⟨245, 4, 1946784, 2208474, 115510885509, 111876859839⟩,
  ⟨215, 1, 2208475, 3480227, 0, 0⟩]

private theorem hst_10_5 : statsWU 271 75 32 = (340494, 52338308, 16447398, 9648153526) := by decide +kernel
private theorem hpr_10_5 : checkProfile yB_lit yT_lit pB_10 pT_10 5 7 2 row_10_5 = true :=
  checkProfile_of_stats yStats_276 hst_10_5 (by decide +kernel)

private def row_10_6 : List AQInterval := [
  ⟨229, 5, 743649, 1157867, 116662577324, 112036040603⟩,
  ⟨234, 5, 1157868, 1347424, 0, 0⟩,
  ⟨240, 5, 1347425, 1503192, 0, 0⟩,
  ⟨235, 4, 1503193, 1745391, 224302899108, 220668873438⟩,
  ⟨241, 4, 1745392, 2019677, 173590885509, 169933489899⟩,
  ⟨247, 4, 2019678, 2314169, 50062899108, 46498983258⟩,
  ⟨240, 3, 2314170, 2769705, 442391166675, 439530686019⟩,
  ⟨226, 1, 2769706, 3480227, 0, 0⟩]

private theorem hst_10_6 : statsWU 270 75 32 = (339042, 51944816, 16375700, 9541517194) := by decide +kernel
private theorem hpr_10_6 : checkProfile yB_lit yT_lit pB_10 pT_10 6 7 2 row_10_6 = true :=
  checkProfile_of_stats yStats_276 hst_10_6 (by decide +kernel)

private def row_10_7 : List AQInterval := [
  ⟨232, 5, 871430, 1232552, 121158552204, 116449345125⟩,
  ⟨237, 5, 1232553, 1426855, 0, 0⟩,
  ⟨240, 5, 1426856, 1500546, 0, 0⟩,
  ⟨235, 4, 1500547, 1741735, 224302899108, 220668873438⟩,
  ⟨240, 4, 1741736, 1979214, 169854892302, 166220866632⟩,
  ⟨246, 4, 1979215, 2273685, 46518905925, 42978360015⟩,
  ⟨248, 4, 2273686, 2364921, 0, 0⟩,
  ⟨252, 4, 2364922, 2516570, 0, 0⟩,
  ⟨230, 2, 2516571, 3480227, 0, 0⟩]

private theorem hst_10_7 : statsWU 269 75 32 = (337590, 51552776, 16304002, 9435666394) := by decide +kernel
private theorem hpr_10_7 : checkProfile yB_lit yT_lit pB_10 pT_10 7 7 2 row_10_7 = true :=
  checkProfile_of_stats yStats_276 hst_10_7 (by decide +kernel)

private def row_10_8 : List AQInterval := [
  ⟨236, 5, 999211, 1376265, 49710560551, 45056971354⟩,
  ⟨241, 5, 1376266, 1519972, 0, 0⟩,
  ⟨236, 4, 1519973, 1779436, 227902892302, 224245509568⟩,
  ⟨241, 4, 1779437, 2013368, 173558885509, 169901502775⟩,
  ⟨247, 4, 2013369, 2308199, 50062899108, 46498983258⟩,
  ⟨253, 4, 2308200, 2549195, 0, 0⟩,
  ⟨244, 3, 2549196, 2989073, 338207176884, 335421480036⟩,
  ⟨244, 2, 2989074, 3480227, 0, 0⟩]

private theorem hst_10_8 : statsWU 268 75 32 = (336138, 51162188, 16232304, 9330598222) := by decide +kernel
private theorem hpr_10_8 : checkProfile yB_lit yT_lit pB_10 pT_10 8 7 2 row_10_8 = true :=
  checkProfile_of_stats yStats_276 hst_10_8 (by decide +kernel)

private def row_10_9 : List AQInterval := [
  ⟨240, 5, 1126992, 1494927, 0, 0⟩,
  ⟨235, 4, 1494928, 1734565, 224270899108, 220636886314⟩,
  ⟨240, 4, 1734566, 1972796, 169822892302, 166188879508⟩,
  ⟨246, 4, 1972797, 2231069, 119278878730, 115621515310⟩,
  ⟨252, 4, 2231070, 2510649, 0, 0⟩,
  ⟨258, 4, 2510650, 2703120, 0, 0⟩,
  ⟨247, 3, 2703121, 3159144, 291743176884, 288976175988⟩,
  ⟨203, 0, 3159145, 3480227, 0, 0⟩]

private theorem hst_10_9 : statsWU 267 75 32 = (334686, 50773052, 16160606, 9226309774) := by decide +kernel
private theorem hpr_10_9 : checkProfile yB_lit yT_lit pB_10 pT_10 9 7 2 row_10_9 = true :=
  checkProfile_of_stats yStats_276 hst_10_9 (by decide +kernel)

private def row_10_10 : List AQInterval := [
  ⟨238, 5, 1254773, 1444461, 0, 0⟩,
  ⟨234, 4, 1444462, 1687677, 220726905925, 217116263071⟩,
  ⟨239, 4, 1687678, 1930500, 166190899108, 162580256254⟩,
  ⟨245, 4, 1930501, 2193804, 115430885509, 111796892029⟩,
  ⟨251, 4, 2193805, 2471226, 0, 0⟩,
  ⟨257, 4, 2471227, 2671391, 0, 0⟩,
  ⟨260, 4, 2671392, 2753873, 0, 0⟩,
  ⟨247, 3, 2753874, 3108163, 291743176884, 288976175988⟩,
  ⟨238, 2, 3108164, 3480227, 0, 0⟩]

private theorem hst_10_10 : statsWU 266 75 32 = (333234, 50385368, 16088908, 9122798146) := by decide +kernel
private theorem hpr_10_10 : checkProfile yB_lit yT_lit pB_10 pT_10 10 7 2 row_10_10 = true :=
  checkProfile_of_stats yStats_276 hst_10_10 (by decide +kernel)

private def row_10_11 : List AQInterval := [
  ⟨243, 5, 1382554, 1548505, 0, 0⟩,
  ⟨236, 4, 1548506, 1769057, 227622892302, 223965622233⟩,
  ⟨241, 4, 1769058, 2004090, 173278885509, 169621615440⟩,
  ⟨246, 4, 2004091, 2261793, 46518905925, 42978360015⟩,
  ⟨252, 4, 2261794, 2504860, 0, 0⟩,
  ⟨258, 4, 2504861, 2696722, 0, 0⟩,
  ⟨262, 4, 2696723, 2797708, 0, 0⟩,
  ⟨248, 3, 2797709, 3120121, 297335171775, 294549474927⟩,
  ⟨253, 3, 3120122, 3480227, 198815176884, 196085567892⟩]

private theorem hst_10_11 : statsWU 265 75 32 = (331782, 49999136, 16017210, 9020060434) := by decide +kernel
private theorem hpr_10_11 : checkProfile yB_lit yT_lit pB_10 pT_10 11 7 2 row_10_11 = true :=
  checkProfile_of_stats yStats_276 hst_10_11 (by decide +kernel)

private def row_10_12 : List AQInterval := [
  ⟨239, 4, 1510335, 1878983, 237806871966, 234080042526⟩,
  ⟨244, 4, 1878984, 2152210, 111606892302, 107996304171⟩,
  ⟨250, 4, 2152211, 2400615, 60966878730, 57332978601⟩,
  ⟨255, 4, 2400616, 2604497, 0, 0⟩,
  ⟨260, 4, 2604498, 2746927, 0, 0⟩,
  ⟨263, 4, 2746928, 2813422, 0, 0⟩,
  ⟨246, 3, 2813423, 2958629, 286215182001, 283466877057⟩,
  ⟨251, 3, 2958630, 3311969, 250871171775, 248104170879⟩,
  ⟨236, 2, 3311970, 3480227, 651679456374, 649667304540⟩]

private theorem hst_10_12 : statsWU 264 75 32 = (330330, 49614356, 15945512, 8918093734) := by decide +kernel
private theorem hpr_10_12 : checkProfile yB_lit yT_lit pB_10 pT_10 12 7 2 row_10_12 = true :=
  checkProfile_of_stats yStats_276 hst_10_12 (by decide +kernel)

private def row_10_13 : List AQInterval := [
  ⟨242, 4, 1638116, 2034232, 176246878730, 172566592811⟩,
  ⟨247, 4, 2034233, 2293714, 49982899108, 46419015448⟩,
  ⟨253, 4, 2293715, 2534740, 0, 0⟩,
  ⟨258, 4, 2534741, 2690421, 0, 0⟩,
  ⟨262, 4, 2690422, 2789397, 0, 0⟩,
  ⟨248, 3, 2789398, 3064521, 297335171775, 294549474927⟩,
  ⟨252, 3, 3064522, 3399015, 193287182001, 190576268961⟩,
  ⟨258, 3, 3399016, 3480227, 163607166675, 160858861731⟩]

private theorem hst_10_13 : statsWU 263 75 32 = (328878, 49231028, 15873814, 8816895142) := by decide +kernel
private theorem hpr_10_13 : checkProfile yB_lit yT_lit pB_10 pT_10 13 7 2 row_10_13 = true :=
  checkProfile_of_stats yStats_276 hst_10_13 (by decide +kernel)

private def row_10_14 : List AQInterval := [
  ⟨245, 4, 1765897, 2130199, 185838858490, 182089560430⟩,
  ⟨249, 4, 2130200, 2361933, 56910885509, 53300439014⟩,
  ⟨254, 4, 2361934, 2566506, 0, 0⟩,
  ⟨259, 4, 2566507, 2714634, 0, 0⟩,
  ⟨263, 4, 2714635, 2804586, 0, 0⟩,
  ⟨248, 3, 2804587, 3057573, 297335171775, 294549474927⟩,
  ⟨252, 3, 3057574, 3392969, 193287182001, 190576268961⟩,
  ⟨258, 3, 3392970, 3480227, 163607166675, 160858861731⟩]

private theorem hst_10_14 : statsWU 262 75 32 = (327426, 48849152, 15802116, 8716461754) := by decide +kernel
private theorem hpr_10_14 : checkProfile yB_lit yT_lit pB_10 pT_10 14 7 2 row_10_14 = true :=
  checkProfile_of_stats yStats_276 hst_10_14 (by decide +kernel)

private def row_10_15 : List AQInterval := [
  ⟨248, 4, 1893678, 2278989, 124398865219, 120695949730⟩,
  ⟨253, 4, 2278990, 2529060, 0, 0⟩,
  ⟨258, 4, 2529061, 2684156, 0, 0⟩,
  ⟨262, 4, 2684157, 2780766, 0, 0⟩,
  ⟨246, 3, 2780767, 2917736, 286215182001, 283466877057⟩,
  ⟨250, 3, 2917737, 3228356, 245279176884, 242530871940⟩,
  ⟨255, 3, 3228357, 3480227, 210071166675, 207304165779⟩]

private theorem hst_10_15 : statsWU 261 75 32 = (325974, 48468728, 15730418, 8616790666) := by decide +kernel
private theorem hpr_10_15 : checkProfile yB_lit yT_lit pB_10 pT_10 15 7 2 row_10_15 = true :=
  checkProfile_of_stats yStats_276 hst_10_15 (by decide +kernel)

private def row_10_16 : List AQInterval := [
  ⟨251, 4, 2021459, 2421798, 62958871966, 59302396990⟩,
  ⟨256, 4, 2421799, 2623359, 0, 0⟩,
  ⟨261, 4, 2623360, 2755725, 0, 0⟩,
  ⟨264, 4, 2755726, 2807560, 0, 0⟩,
  ⟨248, 3, 2807561, 3043950, 297303171775, 294517487803⟩,
  ⟨252, 3, 3043951, 3325978, 256503166675, 253717482703⟩,
  ⟨257, 3, 3325979, 3480227, 157943171775, 155213562783⟩]

private theorem hst_10_16 : statsWU 260 75 32 = (324522, 48089756, 15658720, 8517878974) := by decide +kernel
private theorem hpr_10_16 : checkProfile yB_lit yT_lit pB_10 pT_10 16 7 2 row_10_16 = true :=
  checkProfile_of_stats yStats_276 hst_10_16 (by decide +kernel)

private def row_10_17 : List AQInterval := [
  ⟨254, 4, 2149240, 2505587, 71806851780, 68081837856⟩,
  ⟨258, 4, 2505588, 2677825, 0, 0⟩,
  ⟨262, 4, 2677826, 2771763, 0, 0⟩,
  ⟨248, 3, 2771764, 3037284, 297255171775, 294469507117⟩,
  ⟨252, 3, 3037285, 3321152, 256455166675, 253669502017⟩,
  ⟨257, 3, 3321153, 3480227, 157943171775, 155213562783⟩]

private theorem hst_10_17 : statsWU 259 75 32 = (323070, 47712236, 15587022, 8419723774) := by decide +kernel
private theorem hpr_10_17 : checkProfile yB_lit yT_lit pB_10 pT_10 17 7 2 row_10_17 = true :=
  checkProfile_of_stats yStats_276 hst_10_17 (by decide +kernel)

private def row_10_18 : List AQInterval := [
  ⟨257, 4, 2277021, 2642199, 10550858490, 6872091939⟩,
  ⟨261, 4, 2642200, 2746822, 0, 0⟩,
  ⟨262, 4, 2746823, 2766881, 0, 0⟩,
  ⟨247, 3, 2766882, 2964603, 291663176884, 288896208178⟩,
  ⟨251, 3, 2964604, 3267194, 250791171775, 248024203069⟩,
  ⟨256, 3, 3267195, 3480227, 152351176884, 149640263844⟩]

private theorem hst_10_18 : statsWU 258 75 32 = (321618, 47336168, 15515324, 8322322162) := by decide +kernel
private theorem hpr_10_18 : checkProfile yB_lit yT_lit pB_10 pT_10 18 7 2 row_10_18 = true :=
  checkProfile_of_stats yStats_276 hst_10_18 (by decide +kernel)

private def row_10_19 : List AQInterval := [
  ⟨260, 4, 2404802, 2720732, 0, 0⟩,
  ⟨263, 4, 2720733, 2776635, 0, 0⟩,
  ⟨247, 3, 2776636, 2956308, 291575176884, 288808243587⟩,
  ⟨250, 3, 2956309, 3206355, 245199176884, 242450904130⟩,
  ⟨255, 3, 3206356, 3480227, 209903166675, 207136233378⟩]

private theorem hst_10_19 : statsWU 257 75 32 = (320166, 46961552, 15443626, 8225671234) := by decide +kernel
private theorem hpr_10_19 : checkProfile yB_lit yT_lit pB_10 pT_10 19 7 2 row_10_19 = true :=
  checkProfile_of_stats yStats_276 hst_10_19 (by decide +kernel)

private def row_10_20 : List AQInterval := [
  ⟨264, 4, 2532583, 2775361, 0, 0⟩,
  ⟨247, 3, 2775362, 2946607, 291439176884, 288672298310⟩,
  ⟨250, 3, 2946608, 3200782, 245111176884, 242362939539⟩,
  ⟨254, 3, 3200783, 3468629, 204239171775, 201490934430⟩,
  ⟨259, 3, 3468630, 3480227, 105879176884, 103186963015⟩]

private theorem hst_10_20 : statsWU 256 75 32 = (318714, 46588388, 15371928, 8129768086) := by decide +kernel
private theorem hpr_10_20 : checkProfile yB_lit yT_lit pB_10 pT_10 20 7 2 row_10_20 = true :=
  checkProfile_of_stats yStats_276 hst_10_20 (by decide +kernel)

private def row_10_21 : List AQInterval := [
  ⟨267, 4, 2660364, 2780829, 0, 0⟩,
  ⟨247, 3, 2780830, 2935809, 291247176884, 288480375566⟩,
  ⟨250, 3, 2935810, 3195297, 244975176884, 242226994262⟩,
  ⟨254, 3, 3195298, 3464406, 204103171775, 201354989153⟩,
  ⟨259, 3, 3464407, 3480227, 105855176884, 103162972672⟩]

private theorem hst_10_21 : statsWU 255 75 32 = (317262, 46216676, 15300230, 8034609814) := by decide +kernel
private theorem hpr_10_21 : checkProfile yB_lit yT_lit pB_10 pT_10 21 7 2 row_10_21 = true :=
  checkProfile_of_stats yStats_276 hst_10_21 (by decide +kernel)

private def row_10_22 : List AQInterval := [
  ⟨268, 4, 2788145, 2802168, 0, 0⟩,
  ⟨248, 3, 2802169, 2999352, 296231171775, 293445919149⟩,
  ⟨251, 3, 2999353, 3246039, 250111171775, 247344476684⟩,
  ⟨255, 3, 3246040, 3480227, 146743182001, 144050997103⟩]

private theorem hst_10_22 : statsWU 254 75 32 = (315810, 45846416, 15228532, 7940193514) := by decide +kernel
private theorem hpr_10_22 : checkProfile yB_lit yT_lit pB_10 pT_10 22 7 2 row_10_22 = true :=
  checkProfile_of_stats yStats_276 hst_10_22 (by decide +kernel)

private def row_10_23 : List AQInterval := [
  ⟨251, 3, 2915926, 3240905, 249767171775, 247000615101⟩,
  ⟨255, 3, 3240906, 3480227, 146655182001, 143963032512⟩]

private theorem hst_10_23 : statsWU 253 75 32 = (314358, 45477608, 15156834, 7846516282) := by decide +kernel
private theorem hpr_10_23 : checkProfile yB_lit yT_lit pB_10 pT_10 23 7 2 row_10_23 = true :=
  checkProfile_of_stats yStats_276 hst_10_23 (by decide +kernel)

private def row_10_24 : List AQInterval := [
  ⟨253, 3, 3043707, 3334239, 259559161585, 256755863245⟩,
  ⟨257, 3, 3334240, 3480227, 157183171775, 154453868588⟩]

private theorem hst_10_24 : statsWU 252 75 32 = (312906, 45110252, 15085136, 7753575214) := by decide +kernel
private theorem hpr_10_24 : checkProfile yB_lit yT_lit pB_10 pT_10 24 7 2 row_10_24 = true :=
  checkProfile_of_stats yStats_276 hst_10_24 (by decide +kernel)

private def row_10_25 : List AQInterval := [
  ⟨255, 3, 3171488, 3480227, 207999166675, 205232999500⟩]

private theorem hst_10_25 : statsWU 251 75 32 = (311454, 44744348, 15013438, 7661367406) := by decide +kernel
private theorem hpr_10_25 : checkProfile yB_lit yT_lit pB_10 pT_10 25 7 2 row_10_25 = true :=
  checkProfile_of_stats yStats_276 hst_10_25 (by decide +kernel)

private def group10 : List (ℕ × List AQInterval) := [(5, row_10_5), (6, row_10_6), (7, row_10_7), (8, row_10_8), (9, row_10_9), (10, row_10_10), (11, row_10_11), (12, row_10_12), (13, row_10_13), (14, row_10_14), (15, row_10_15), (16, row_10_16), (17, row_10_17), (18, row_10_18), (19, row_10_19), (20, row_10_20), (21, row_10_21), (22, row_10_22), (23, row_10_23), (24, row_10_24), (25, row_10_25)]

theorem group10_ok : checkGroup 7 2 group10 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_10
  unfold group10
  refine checkGroup_go_cons rfl hpr_10_5 ?_
  refine checkGroup_go_cons rfl hpr_10_6 ?_
  refine checkGroup_go_cons rfl hpr_10_7 ?_
  refine checkGroup_go_cons rfl hpr_10_8 ?_
  refine checkGroup_go_cons rfl hpr_10_9 ?_
  refine checkGroup_go_cons rfl hpr_10_10 ?_
  refine checkGroup_go_cons rfl hpr_10_11 ?_
  refine checkGroup_go_cons rfl hpr_10_12 ?_
  refine checkGroup_go_cons rfl hpr_10_13 ?_
  refine checkGroup_go_cons rfl hpr_10_14 ?_
  refine checkGroup_go_cons rfl hpr_10_15 ?_
  refine checkGroup_go_cons rfl hpr_10_16 ?_
  refine checkGroup_go_cons rfl hpr_10_17 ?_
  refine checkGroup_go_cons rfl hpr_10_18 ?_
  refine checkGroup_go_cons rfl hpr_10_19 ?_
  refine checkGroup_go_cons rfl hpr_10_20 ?_
  refine checkGroup_go_cons rfl hpr_10_21 ?_
  refine checkGroup_go_cons rfl hpr_10_22 ?_
  refine checkGroup_go_cons rfl hpr_10_23 ?_
  refine checkGroup_go_cons rfl hpr_10_24 ?_
  refine checkGroup_go_cons rfl hpr_10_25 ?_
  exact checkGroup_go_nil

private def pB_11 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1439)) (.node (.leaf 2908) (.leaf 4419))) (.node (.node (.leaf 7353) (.leaf 10356)) (.node (.leaf 13429) (.leaf 17917)))) (.node (.node (.node (.leaf 22500) (.leaf 27188)) (.node (.leaf 33271) (.leaf 39481))) (.node (.node (.leaf 45820) (.leaf 53539)) (.node (.leaf 61407) (.leaf 69432))))) (.node (.node (.node (.node (.leaf 78813) (.leaf 88368)) (.node (.leaf 98100) (.leaf 109166))) (.node (.node (.leaf 120424) (.leaf 131880)) (.node (.leaf 144642) (.leaf 157614)))) (.node (.node (.node (.leaf 170800) (.leaf 185263)) (.node (.leaf 199950) (.leaf 214865))) (.node (.node (.leaf 231025) (.leaf 247420)) (.node (.leaf 264054) (.leaf 281898)))))) (.node (.node (.node (.node (.node (.leaf 299985) (.leaf 318320)) (.node (.leaf 337828) (.leaf 357587))) (.node (.node (.leaf 377601) (.leaf 398752)) (.node (.leaf 420159) (.leaf 441830)))) (.node (.node (.node (.leaf 464598) (.leaf 487630)) (.node (.leaf 510930) (.leaf 535291))) (.node (.node (.leaf 559918) (.leaf 584822)) (.node (.leaf 610744) (.leaf 636940))))) (.node (.node (.node (.node (.leaf 663414) (.leaf 690870)) (.node (.leaf 718599) (.leaf 746615))) (.node (.node (.leaf 775567) (.leaf 804800)) (.node (.leaf 834318) (.leaf 864736)))) (.node (.node (.node (.leaf 895431) (.leaf 926420)) (.node (.leaf 958260) (.leaf 990385))) (.node (.node (.leaf 1022800) (.leaf 1056030)) (.node (.leaf 1089540) (.leaf 1123349))))))) (.node (.node (.node (.node (.node (.node (.leaf 1157924) (.leaf 1192787)) (.node (.leaf 1227945) (.leaf 1263833))) (.node (.node (.leaf 1300004) (.leaf 1336479)) (.node (.leaf 1373635) (.leaf 1411082)))) (.node (.node (.node (.leaf 1448829) (.leaf 1487221)) (.node (.leaf 1525899) (.leaf 1564886))) (.node (.node (.leaf 1604469) (.leaf 1644346)) (.node (.leaf 1684528) (.leaf 1725270))))) (.node (.node (.node (.node (.leaf 1766301) (.leaf 1807646)) (.node (.leaf 1849502) (.leaf 1891655))) (.node (.node (.leaf 1934118) (.leaf 1977056)) (.node (.leaf 2020286) (.leaf 2063835)))) (.node (.node (.node (.leaf 2107810) (.leaf 2152085)) (.node (.leaf 2196675) (.leaf 2241655))) (.node (.node (.leaf 2286930) (.leaf 2332529)) (.node (.leaf 2378469) (.leaf 2424712)))))) (.node (.node (.node (.node (.node (.leaf 2471275) (.leaf 2518143)) (.node (.leaf 2565310) (.leaf 2612761))) (.node (.node (.leaf 2660514) (.leaf 2708530)) (.node (.leaf 2756827) (.leaf 2805391)))) (.node (.node (.node (.leaf 2854215) (.leaf 2903285)) (.node (.leaf 2952620) (.leaf 3002180))) (.node (.node (.leaf 3051984) (.leaf 3102019)) (.node (.leaf 3152277) (.leaf 3202745))))) (.node (.node (.node (.node (.leaf 3253443) (.leaf 3304330)) (.node (.leaf 3355426) (.leaf 3406719))) (.node (.node (.leaf 3458200) (.leaf 3509857)) (.node (.leaf 3561711) (.leaf 3613720)))) (.node (.node (.node (.leaf 3665905) (.leaf 3718255)) (.node (.leaf 3770760) (.leaf 3823410))) (.node (.node (.leaf 3876195) (.leaf 3929106)) (.node (.leaf 3982134) (.leaf 4035270)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4088506) (.leaf 4141834)) (.node (.leaf 4195246) (.leaf 4248735))) (.node (.node (.leaf 4302294) (.leaf 4355916)) (.node (.leaf 4409595) (.leaf 4463325)))) (.node (.node (.node (.leaf 4517100) (.leaf 4570915)) (.node (.leaf 4624765) (.leaf 4678645))) (.node (.node (.leaf 4732551) (.leaf 4786479)) (.node (.leaf 4840425) (.leaf 4894386))))) (.node (.node (.node (.node (.leaf 4948359) (.leaf 5002341)) (.node (.leaf 5056330) (.leaf 5110324))) (.node (.node (.leaf 5164321) (.leaf 5218320)) (.node (.leaf 5272320) (.leaf 5326320)))) (.node (.node (.node (.leaf 5380320) (.leaf 5434320)) (.node (.leaf 5488320) (.leaf 5542320))) (.node (.node (.leaf 5596320) (.leaf 5650320)) (.node (.leaf 5704320) (.leaf 5758320)))))) (.node (.node (.node (.node (.node (.leaf 5812320) (.leaf 5866320)) (.node (.leaf 5920320) (.leaf 5974320))) (.node (.node (.leaf 6028320) (.leaf 6082320)) (.node (.leaf 6136320) (.leaf 6190320)))) (.node (.node (.node (.leaf 6244320) (.leaf 6298320)) (.node (.leaf 6352320) (.leaf 6406320))) (.node (.node (.leaf 6460320) (.leaf 6514320)) (.node (.leaf 6568320) (.leaf 6622320))))) (.node (.node (.node (.node (.leaf 6676320) (.leaf 6730320)) (.node (.leaf 6784320) (.leaf 6838320))) (.node (.node (.leaf 6892320) (.leaf 6946320)) (.node (.leaf 7000320) (.leaf 7054320)))) (.node (.node (.node (.leaf 7108320) (.leaf 7162320)) (.node (.leaf 7216320) (.leaf 7270320))) (.node (.node (.leaf 7324320) (.leaf 7378320)) (.node (.leaf 7432320) (.leaf 7486320))))))) (.node (.node (.node (.node (.node (.node (.leaf 7540320) (.leaf 7594320)) (.node (.leaf 7648320) (.leaf 7702320))) (.node (.node (.leaf 7756320) (.leaf 7810320)) (.node (.leaf 7864320) (.leaf 7918320)))) (.node (.node (.node (.leaf 7972320) (.leaf 8026320)) (.node (.leaf 8080320) (.leaf 8134320))) (.node (.node (.leaf 8188320) (.leaf 8242320)) (.node (.leaf 8296320) (.leaf 8350320))))) (.node (.node (.node (.node (.leaf 8404320) (.leaf 8458320)) (.node (.leaf 8512320) (.leaf 8566320))) (.node (.node (.leaf 8620320) (.leaf 8674320)) (.node (.leaf 8728320) (.leaf 8782320)))) (.node (.node (.node (.leaf 8836320) (.leaf 8890320)) (.node (.leaf 8944320) (.leaf 8998320))) (.node (.node (.leaf 9052320) (.leaf 9106320)) (.node (.leaf 9160320) (.leaf 9214320)))))) (.node (.node (.node (.node (.node (.leaf 9268320) (.leaf 9322320)) (.node (.leaf 9376320) (.leaf 9430320))) (.node (.node (.leaf 9484320) (.leaf 9538320)) (.node (.leaf 9592320) (.leaf 9646320)))) (.node (.node (.node (.leaf 9700320) (.leaf 9754320)) (.node (.leaf 9808320) (.leaf 9862320))) (.node (.node (.leaf 9916320) (.leaf 9970320)) (.node (.leaf 10024320) (.leaf 10078320))))) (.node (.node (.node (.node (.leaf 10132320) (.leaf 10186320)) (.node (.leaf 10240320) (.leaf 10294320))) (.node (.node (.leaf 10348320) (.leaf 10402320)) (.node (.leaf 10456320) (.leaf 10510320)))) (.node (.node (.node (.leaf 10564320) (.leaf 10618320)) (.node (.leaf 10672320) (.leaf 10726320))) (.node (.node (.leaf 10780320) (.leaf 10834320)) (.node (.leaf 10888320) (.leaf 10942320))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10996320) (.leaf 11050320)) (.node (.leaf 11104320) (.leaf 11158320))) (.node (.node (.leaf 11212320) (.leaf 11266320)) (.node (.leaf 11320320) (.leaf 11374320)))) (.node (.node (.node (.leaf 11428320) (.leaf 11482320)) (.node (.leaf 11536320) (.leaf 11590320))) (.node (.node (.leaf 11644320) (.leaf 11698320)) (.node (.leaf 11752320) (.leaf 11806320))))) (.node (.node (.node (.node (.leaf 11860320) (.leaf 11914320)) (.node (.leaf 11968320) (.leaf 12022320))) (.node (.node (.leaf 12076320) (.leaf 12130320)) (.node (.leaf 12184320) (.leaf 12238320)))) (.node (.node (.node (.leaf 12292320) (.leaf 12346320)) (.node (.leaf 12400320) (.leaf 12454320))) (.node (.node (.leaf 12508320) (.leaf 12562320)) (.node (.leaf 12616320) (.leaf 12670320)))))) (.node (.node (.node (.node (.node (.leaf 12724320) (.leaf 12778320)) (.node (.leaf 12832320) (.leaf 12886320))) (.node (.node (.leaf 12940320) (.leaf 12994320)) (.node (.leaf 13048320) (.leaf 13102320)))) (.node (.node (.node (.leaf 13156320) (.leaf 13210320)) (.node (.leaf 13264320) (.leaf 13318320))) (.node (.node (.leaf 13372320) (.leaf 13426320)) (.node (.leaf 13480320) (.leaf 13534320))))) (.node (.node (.node (.node (.leaf 13588320) (.leaf 13642320)) (.node (.leaf 13696320) (.leaf 13750320))) (.node (.node (.leaf 13804320) (.leaf 13858320)) (.node (.leaf 13912320) (.leaf 13966320)))) (.node (.node (.node (.leaf 14020320) (.leaf 14074320)) (.node (.leaf 14128320) (.leaf 14182320))) (.node (.node (.leaf 14236320) (.leaf 14290320)) (.node (.leaf 14344320) (.leaf 14398320))))))) (.node (.node (.node (.node (.node (.node (.leaf 14452320) (.leaf 14506320)) (.node (.leaf 14560320) (.leaf 14614320))) (.node (.node (.leaf 14668320) (.leaf 14722320)) (.node (.leaf 14776320) (.leaf 14830320)))) (.node (.node (.node (.leaf 14884320) (.leaf 14938320)) (.node (.leaf 14992320) (.leaf 15046320))) (.node (.node (.leaf 15100320) (.leaf 15154320)) (.node (.leaf 15208320) (.leaf 15262320))))) (.node (.node (.node (.node (.leaf 15316320) (.leaf 15370320)) (.node (.leaf 15424320) (.leaf 15478320))) (.node (.node (.leaf 15532320) (.leaf 15586320)) (.node (.leaf 15640320) (.leaf 15694320)))) (.node (.node (.node (.leaf 15748320) (.leaf 15802320)) (.node (.leaf 15856320) (.leaf 15910320))) (.node (.node (.leaf 15964320) (.leaf 16018320)) (.node (.leaf 16072320) (.leaf 16126320)))))) (.node (.node (.node (.node (.node (.leaf 16180320) (.leaf 16234320)) (.node (.leaf 16288320) (.leaf 16342320))) (.node (.node (.leaf 16396320) (.leaf 16450320)) (.node (.leaf 16504320) (.leaf 16558320)))) (.node (.node (.node (.leaf 16612320) (.leaf 16666320)) (.node (.leaf 16720320) (.leaf 16774320))) (.node (.node (.leaf 16828320) (.leaf 16882320)) (.node (.leaf 16936320) (.leaf 16990320))))) (.node (.node (.node (.node (.leaf 17044320) (.leaf 17098320)) (.node (.leaf 17152320) (.leaf 17206320))) (.node (.node (.leaf 17260320) (.leaf 17314320)) (.node (.leaf 17368320) (.leaf 17422320)))) (.node (.node (.node (.leaf 17476320) (.leaf 17530320)) (.node (.leaf 17584320) (.leaf 17638320))) (.node (.node (.leaf 17692320) (.leaf 17746320)) (.node (.leaf 17800320) (.leaf 17854320)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17908320) (.leaf 17962320)) (.node (.leaf 18016320) (.leaf 18070320))) (.node (.node (.leaf 18124320) (.leaf 18178320)) (.node (.leaf 18232320) (.leaf 18286320)))) (.node (.node (.node (.leaf 18340320) (.leaf 18394320)) (.node (.leaf 18448320) (.leaf 18502320))) (.node (.node (.leaf 18556320) (.leaf 18610320)) (.node (.leaf 18664320) (.leaf 18718320))))) (.node (.node (.node (.node (.leaf 18772320) (.leaf 18826320)) (.node (.leaf 18880320) (.leaf 18934320))) (.node (.node (.leaf 18988320) (.leaf 19042320)) (.node (.leaf 19096320) (.leaf 19150320)))) (.node (.node (.node (.leaf 19204320) (.leaf 19258320)) (.node (.leaf 19312320) (.leaf 19366320))) (.node (.node (.leaf 19420320) (.leaf 19474320)) (.node (.leaf 19528320) (.leaf 19582320)))))) (.node (.node (.node (.node (.node (.leaf 19636320) (.leaf 19690320)) (.node (.leaf 19744320) (.leaf 19798320))) (.node (.node (.leaf 19852320) (.leaf 19906320)) (.node (.leaf 19960320) (.leaf 20014320)))) (.node (.node (.node (.leaf 20068320) (.leaf 20122320)) (.node (.leaf 20176320) (.leaf 20230320))) (.node (.node (.leaf 20284320) (.leaf 20338320)) (.node (.leaf 20392320) (.leaf 20446320))))) (.node (.node (.node (.node (.leaf 20500320) (.leaf 20554320)) (.node (.leaf 20608320) (.leaf 20662320))) (.node (.node (.leaf 20716320) (.leaf 20770320)) (.node (.leaf 20824320) (.leaf 20878320)))) (.node (.node (.node (.leaf 20932320) (.leaf 20986320)) (.node (.leaf 21040320) (.leaf 21094320))) (.node (.node (.leaf 21148320) (.leaf 21202320)) (.node (.leaf 21256320) (.leaf 21310320))))))) (.node (.node (.node (.node (.node (.node (.leaf 21364320) (.leaf 21418320)) (.node (.leaf 21472320) (.leaf 21526320))) (.node (.node (.leaf 21580320) (.leaf 21634320)) (.node (.leaf 21688320) (.leaf 21742320)))) (.node (.node (.node (.leaf 21796320) (.leaf 21850320)) (.node (.leaf 21904320) (.leaf 21958320))) (.node (.node (.leaf 22012320) (.leaf 22066320)) (.node (.leaf 22120320) (.leaf 22174320))))) (.node (.node (.node (.node (.leaf 22228320) (.leaf 22282320)) (.node (.leaf 22336320) (.leaf 22390320))) (.node (.node (.leaf 22444320) (.leaf 22498320)) (.node (.leaf 22552320) (.leaf 22606320)))) (.node (.node (.node (.leaf 22660320) (.leaf 22714320)) (.node (.leaf 22768320) (.leaf 22822320))) (.node (.node (.leaf 22876320) (.leaf 22930320)) (.node (.leaf 22984320) (.leaf 23038320)))))) (.node (.node (.node (.node (.node (.leaf 23092320) (.leaf 23146320)) (.node (.leaf 23200320) (.leaf 23254320))) (.node (.node (.leaf 23308320) (.leaf 23362320)) (.node (.leaf 23416320) (.leaf 23470320)))) (.node (.node (.node (.leaf 23524320) (.leaf 23578320)) (.node (.leaf 23632320) (.leaf 23686320))) (.node (.node (.leaf 23740320) (.leaf 23794320)) (.node (.leaf 23848320) (.leaf 23902320))))) (.node (.node (.node (.node (.leaf 23956320) (.leaf 24010320)) (.node (.leaf 24064320) (.leaf 24118320))) (.node (.node (.leaf 24172320) (.leaf 24226320)) (.node (.leaf 24280320) (.leaf 24334320)))) (.node (.node (.node (.leaf 24388320) (.leaf 24442320)) (.node (.leaf 24496320) (.leaf 24550320))) (.node (.node (.leaf 24604320) (.leaf 24658320)) (.node (.leaf 24712320) (.leaf 24766320))))))))))
private def pT_11 : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21944)) (.node (.leaf 24528) (.leaf 27331))) (.node (.node (.leaf 30365) (.leaf 33640)) (.node (.leaf 37169) (.leaf 40961)))) (.node (.node (.node (.leaf 45030) (.leaf 49385)) (.node (.leaf 54040) (.leaf 59004))) (.node (.node (.leaf 64292) (.leaf 69912)) (.node (.leaf 75880) (.leaf 82204))))) (.node (.node (.node (.node (.leaf 88900) (.leaf 95976)) (.node (.leaf 103449) (.leaf 111326))) (.node (.node (.leaf 119625) (.leaf 128353)) (.node (.leaf 137528) (.leaf 147157)))) (.node (.node (.node (.leaf 157259) (.leaf 167840)) (.node (.leaf 178920) (.leaf 190505))) (.node (.node (.leaf 202614) (.leaf 215254)) (.node (.leaf 228444) (.leaf 242190))))))) (.node (.node (.node (.node (.node (.node (.leaf 256512) (.leaf 271416)) (.node (.leaf 286921) (.leaf 303034))) (.node (.node (.leaf 319774) (.leaf 337147)) (.node (.leaf 355173) (.leaf 373858)))) (.node (.node (.node (.leaf 393221) (.leaf 413269)) (.node (.leaf 434021) (.leaf 455483))) (.node (.node (.leaf 477675) (.leaf 500603)) (.node (.leaf 524286) (.leaf 548731))))) (.node (.node (.node (.node (.leaf 573957) (.leaf 599970)) (.node (.leaf 626790) (.leaf 654423))) (.node (.node (.leaf 682888) (.leaf 712192)) (.node (.leaf 742354) (.leaf 773380)))) (.node (.node (.node (.leaf 805290) (.leaf 838090)) (.node (.leaf 871799) (.leaf 906424))) (.node (.node (.leaf 941984) (.leaf 978485)) (.node (.leaf 1015947) (.leaf 1054376)))))) (.node (.node (.node (.node (.node (.leaf 1093791) (.leaf 1134199)) (.node (.leaf 1175618) (.leaf 1218055))) (.node (.node (.leaf 1261528) (.leaf 1306044)) (.node (.leaf 1351620) (.leaf 1398264)))) (.node (.node (.node (.leaf 1445992) (.leaf 1494812)) (.node (.leaf 1544740) (.leaf 1595784))) (.node (.node (.leaf 1647959) (.leaf 1701274)) (.node (.leaf 1755743) (.leaf 1811375))))) (.node (.node (.node (.node (.leaf 1868184) (.leaf 1926179)) (.node (.leaf 1985373) (.leaf 2045776))) (.node (.node (.leaf 2107400) (.leaf 2170255)) (.node (.leaf 2234353) (.leaf 2299704)))) (.node (.node (.node (.leaf 2366319) (.leaf 2434209)) (.node (.leaf 2503384) (.leaf 2573854))) (.node (.node (.leaf 2645629) (.leaf 2718718)) (.node (.leaf 2793130) (.leaf 2868874)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2945958) (.leaf 3024390)) (.node (.leaf 3104178) (.leaf 3185329))) (.node (.node (.leaf 3267850) (.leaf 3351748)) (.node (.leaf 3437029) (.leaf 3523699)))) (.node (.node (.node (.leaf 3611764) (.leaf 3701229)) (.node (.leaf 3792099) (.leaf 3884379))) (.node (.node (.leaf 3978073) (.leaf 4073185)) (.node (.leaf 4169719) (.leaf 4267678))))) (.node (.node (.node (.node (.leaf 4367065) (.leaf 4467883)) (.node (.leaf 4570134) (.leaf 4673820))) (.node (.node (.leaf 4778943) (.leaf 4885504)) (.node (.leaf 4993504) (.leaf 5102944)))) (.node (.node (.node (.leaf 5213824) (.leaf 5326144)) (.node (.leaf 5439904) (.leaf 5555104))) (.node (.node (.leaf 5671744) (.leaf 5789824)) (.node (.leaf 5909344) (.leaf 6030304)))))) (.node (.node (.node (.node (.node (.leaf 6152704) (.leaf 6276544)) (.node (.leaf 6401824) (.leaf 6528544))) (.node (.node (.leaf 6656704) (.leaf 6786304)) (.node (.leaf 6917344) (.leaf 7049824)))) (.node (.node (.node (.leaf 7183744) (.leaf 7319104)) (.node (.leaf 7455904) (.leaf 7594144))) (.node (.node (.leaf 7733824) (.leaf 7874944)) (.node (.leaf 8017504) (.leaf 8161504))))) (.node (.node (.node (.node (.leaf 8306944) (.leaf 8453824)) (.node (.leaf 8602144) (.leaf 8751904))) (.node (.node (.leaf 8903104) (.leaf 9055744)) (.node (.leaf 9209824) (.leaf 9365344)))) (.node (.node (.node (.leaf 9522304) (.leaf 9680704)) (.node (.leaf 9840544) (.leaf 10001824))) (.node (.node (.leaf 10164544) (.leaf 10328704)) (.node (.leaf 10494304) (.leaf 10661344))))))) (.node (.node (.node (.node (.node (.node (.leaf 10829824) (.leaf 10999744)) (.node (.leaf 11171104) (.leaf 11343904))) (.node (.node (.leaf 11518144) (.leaf 11693824)) (.node (.leaf 11870944) (.leaf 12049504)))) (.node (.node (.node (.leaf 12229504) (.leaf 12410944)) (.node (.leaf 12593824) (.leaf 12778144))) (.node (.node (.leaf 12963904) (.leaf 13151104)) (.node (.leaf 13339744) (.leaf 13529824))))) (.node (.node (.node (.node (.leaf 13721344) (.leaf 13914304)) (.node (.leaf 14108704) (.leaf 14304544))) (.node (.node (.leaf 14501824) (.leaf 14700544)) (.node (.leaf 14900704) (.leaf 15102304)))) (.node (.node (.node (.leaf 15305344) (.leaf 15509824)) (.node (.leaf 15715744) (.leaf 15923104))) (.node (.node (.leaf 16131904) (.leaf 16342144)) (.node (.leaf 16553824) (.leaf 16766944)))))) (.node (.node (.node (.node (.node (.leaf 16981504) (.leaf 17197504)) (.node (.leaf 17414944) (.leaf 17633824))) (.node (.node (.leaf 17854144) (.leaf 18075904)) (.node (.leaf 18299104) (.leaf 18523744)))) (.node (.node (.node (.leaf 18749824) (.leaf 18977344)) (.node (.leaf 19206304) (.leaf 19436704))) (.node (.node (.leaf 19668544) (.leaf 19901824)) (.node (.leaf 20136544) (.leaf 20372704))))) (.node (.node (.node (.node (.leaf 20610304) (.leaf 20849344)) (.node (.leaf 21089824) (.leaf 21331744))) (.node (.node (.leaf 21575104) (.leaf 21819904)) (.node (.leaf 22066144) (.leaf 22313824)))) (.node (.node (.node (.leaf 22562944) (.leaf 22813504)) (.node (.leaf 23065504) (.leaf 23318944))) (.node (.node (.leaf 23573824) (.leaf 23830144)) (.node (.leaf 24087904) (.leaf 24347104))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24607744) (.leaf 24869824)) (.node (.leaf 25133344) (.leaf 25398304))) (.node (.node (.leaf 25664704) (.leaf 25932544)) (.node (.leaf 26201824) (.leaf 26472544)))) (.node (.node (.node (.leaf 26744704) (.leaf 27018304)) (.node (.leaf 27293344) (.leaf 27569824))) (.node (.node (.leaf 27847744) (.leaf 28127104)) (.node (.leaf 28407904) (.leaf 28690144))))) (.node (.node (.node (.node (.leaf 28973824) (.leaf 29258944)) (.node (.leaf 29545504) (.leaf 29833504))) (.node (.node (.leaf 30122944) (.leaf 30413824)) (.node (.leaf 30706144) (.leaf 30999904)))) (.node (.node (.node (.leaf 31295104) (.leaf 31591744)) (.node (.leaf 31889824) (.leaf 32189344))) (.node (.node (.leaf 32490304) (.leaf 32792704)) (.node (.leaf 33096544) (.leaf 33401824)))))) (.node (.node (.node (.node (.node (.leaf 33708544) (.leaf 34016704)) (.node (.leaf 34326304) (.leaf 34637344))) (.node (.node (.leaf 34949824) (.leaf 35263744)) (.node (.leaf 35579104) (.leaf 35895904)))) (.node (.node (.node (.leaf 36214144) (.leaf 36533824)) (.node (.leaf 36854944) (.leaf 37177504))) (.node (.node (.leaf 37501504) (.leaf 37826944)) (.node (.leaf 38153824) (.leaf 38482144))))) (.node (.node (.node (.node (.leaf 38811904) (.leaf 39143104)) (.node (.leaf 39475744) (.leaf 39809824))) (.node (.node (.leaf 40145344) (.leaf 40482304)) (.node (.leaf 40820704) (.leaf 41160544)))) (.node (.node (.node (.leaf 41501824) (.leaf 41844544)) (.node (.leaf 42188704) (.leaf 42534304))) (.node (.node (.leaf 42881344) (.leaf 43229824)) (.node (.leaf 43579744) (.leaf 43931104))))))) (.node (.node (.node (.node (.node (.node (.leaf 44283904) (.leaf 44638144)) (.node (.leaf 44993824) (.leaf 45350944))) (.node (.node (.leaf 45709504) (.leaf 46069504)) (.node (.leaf 46430944) (.leaf 46793824)))) (.node (.node (.node (.leaf 47158144) (.leaf 47523904)) (.node (.leaf 47891104) (.leaf 48259744))) (.node (.node (.leaf 48629824) (.leaf 49001344)) (.node (.leaf 49374304) (.leaf 49748704))))) (.node (.node (.node (.node (.leaf 50124544) (.leaf 50501824)) (.node (.leaf 50880544) (.leaf 51260704))) (.node (.node (.leaf 51642304) (.leaf 52025344)) (.node (.leaf 52409824) (.leaf 52795744)))) (.node (.node (.node (.leaf 53183104) (.leaf 53571904)) (.node (.leaf 53962144) (.leaf 54353824))) (.node (.node (.leaf 54746944) (.leaf 55141504)) (.node (.leaf 55537504) (.leaf 55934944)))))) (.node (.node (.node (.node (.node (.leaf 56333824) (.leaf 56734144)) (.node (.leaf 57135904) (.leaf 57539104))) (.node (.node (.leaf 57943744) (.leaf 58349824)) (.node (.leaf 58757344) (.leaf 59166304)))) (.node (.node (.node (.leaf 59576704) (.leaf 59988544)) (.node (.leaf 60401824) (.leaf 60816544))) (.node (.node (.leaf 61232704) (.leaf 61650304)) (.node (.leaf 62069344) (.leaf 62489824))))) (.node (.node (.node (.node (.leaf 62911744) (.leaf 63335104)) (.node (.leaf 63759904) (.leaf 64186144))) (.node (.node (.leaf 64613824) (.leaf 65042944)) (.node (.leaf 65473504) (.leaf 65905504)))) (.node (.node (.node (.leaf 66338944) (.leaf 66773824)) (.node (.leaf 67210144) (.leaf 67647904))) (.node (.node (.leaf 68087104) (.leaf 68527744)) (.node (.leaf 68969824) (.leaf 69413344)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 69858304) (.leaf 70304704)) (.node (.leaf 70752544) (.leaf 71201824))) (.node (.node (.leaf 71652544) (.leaf 72104704)) (.node (.leaf 72558304) (.leaf 73013344)))) (.node (.node (.node (.leaf 73469824) (.leaf 73927744)) (.node (.leaf 74387104) (.leaf 74847904))) (.node (.node (.leaf 75310144) (.leaf 75773824)) (.node (.leaf 76238944) (.leaf 76705504))))) (.node (.node (.node (.node (.leaf 77173504) (.leaf 77642944)) (.node (.leaf 78113824) (.leaf 78586144))) (.node (.node (.leaf 79059904) (.leaf 79535104)) (.node (.leaf 80011744) (.leaf 80489824)))) (.node (.node (.node (.leaf 80969344) (.leaf 81450304)) (.node (.leaf 81932704) (.leaf 82416544))) (.node (.node (.leaf 82901824) (.leaf 83388544)) (.node (.leaf 83876704) (.leaf 84366304)))))) (.node (.node (.node (.node (.node (.leaf 84857344) (.leaf 85349824)) (.node (.leaf 85843744) (.leaf 86339104))) (.node (.node (.leaf 86835904) (.leaf 87334144)) (.node (.leaf 87833824) (.leaf 88334944)))) (.node (.node (.node (.leaf 88837504) (.leaf 89341504)) (.node (.leaf 89846944) (.leaf 90353824))) (.node (.node (.leaf 90862144) (.leaf 91371904)) (.node (.leaf 91883104) (.leaf 92395744))))) (.node (.node (.node (.node (.leaf 92909824) (.leaf 93425344)) (.node (.leaf 93942304) (.leaf 94460704))) (.node (.node (.leaf 94980544) (.leaf 95501824)) (.node (.leaf 96024544) (.leaf 96548704)))) (.node (.node (.node (.leaf 97074304) (.leaf 97601344)) (.node (.leaf 98129824) (.leaf 98659744))) (.node (.node (.leaf 99191104) (.leaf 99723904)) (.node (.leaf 100258144) (.leaf 100793824))))))) (.node (.node (.node (.node (.node (.node (.leaf 101330944) (.leaf 101869504)) (.node (.leaf 102409504) (.leaf 102950944))) (.node (.node (.leaf 103493824) (.leaf 104038144)) (.node (.leaf 104583904) (.leaf 105131104)))) (.node (.node (.node (.leaf 105679744) (.leaf 106229824)) (.node (.leaf 106781344) (.leaf 107334304))) (.node (.node (.leaf 107888704) (.leaf 108444544)) (.node (.leaf 109001824) (.leaf 109560544))))) (.node (.node (.node (.node (.leaf 110120704) (.leaf 110682304)) (.node (.leaf 111245344) (.leaf 111809824))) (.node (.node (.leaf 112375744) (.leaf 112943104)) (.node (.leaf 113511904) (.leaf 114082144)))) (.node (.node (.node (.leaf 114653824) (.leaf 115226944)) (.node (.leaf 115801504) (.leaf 116377504))) (.node (.node (.leaf 116954944) (.leaf 117533824)) (.node (.leaf 118114144) (.leaf 118695904)))))) (.node (.node (.node (.node (.node (.leaf 119279104) (.leaf 119863744)) (.node (.leaf 120449824) (.leaf 121037344))) (.node (.node (.leaf 121626304) (.leaf 122216704)) (.node (.leaf 122808544) (.leaf 123401824)))) (.node (.node (.node (.leaf 123996544) (.leaf 124592704)) (.node (.leaf 125190304) (.leaf 125789344))) (.node (.node (.leaf 126389824) (.leaf 126991744)) (.node (.leaf 127595104) (.leaf 128199904))))) (.node (.node (.node (.node (.leaf 128806144) (.leaf 129413824)) (.node (.leaf 130022944) (.leaf 130633504))) (.node (.node (.leaf 131245504) (.leaf 131858944)) (.node (.leaf 132473824) (.leaf 133090144)))) (.node (.node (.node (.leaf 133707904) (.leaf 134327104)) (.node (.leaf 134947744) (.leaf 135569824))) (.node (.node (.leaf 136193344) (.leaf 136818304)) (.node (.leaf 137444704) (.leaf 138072544))))))))))

private theorem hpT_11 : buildWUTables (W_BIG - 7) (U_BIG - 3) = (pB_11, pT_11) := by decide +kernel

private def row_11_4 : List AQInterval := [
  ⟨222, 5, 488087, 891690, 163798552204, 159072187855⟩,
  ⟨227, 5, 891691, 1105259, 19766594190, 15233337651⟩,
  ⟨229, 5, 1105260, 1165322, 0, 0⟩,
  ⟨232, 5, 1165323, 1242496, 0, 0⟩,
  ⟨229, 4, 1242497, 1461553, 271262885509, 267566189128⟩,
  ⟨234, 4, 1461554, 1737225, 146598905925, 143018090325⟩,
  ⟨240, 4, 1737226, 2000146, 95214892302, 91610899902⟩,
  ⟨199, 0, 2000147, 3480227, 0, 0⟩]

private theorem hst_11_4 : statsWU 272 75 31 = (339120, 52296000, 16322832, 9674847120) := by decide +kernel
private theorem hpr_11_4 : checkProfile yB_lit yT_lit pB_11 pT_11 4 7 3 row_11_4 = true :=
  checkProfile_of_stats yStats_276 hst_11_4 (by decide +kernel)

private def row_11_5 : List AQInterval := [
  ⟨225, 5, 615868, 1013027, 92006568925, 87362916781⟩,
  ⟨230, 5, 1013028, 1189606, 0, 0⟩,
  ⟨235, 5, 1189607, 1308643, 0, 0⟩,
  ⟨231, 4, 1308644, 1580435, 207262899108, 203635729908⟩,
  ⟨237, 4, 1580436, 1850034, 156070885509, 152420539509⟩,
  ⟨243, 4, 1850035, 2139401, 34462899108, 30905260308⟩,
  ⟨237, 3, 2139402, 2593447, 429719166675, 426863784915⟩,
  ⟨204, 0, 2593448, 3480227, 0, 0⟩]

private theorem hst_11_5 : statsWU 271 75 31 = (337680, 51904320, 16251968, 9568310160) := by decide +kernel
private theorem hpr_11_5 : checkProfile yB_lit yT_lit pB_11 pT_11 5 7 3 row_11_5 = true :=
  checkProfile_of_stats yStats_276 hst_11_5 (by decide +kernel)

private def row_11_6 : List AQInterval := [
  ⟨229, 5, 743649, 1154457, 21622577324, 17034282323⟩,
  ⟨234, 5, 1154458, 1284263, 0, 0⟩,
  ⟨228, 4, 1284264, 1441889, 198302919588, 194745280788⟩,
  ⟨234, 4, 1441890, 1730994, 146598905925, 143018090325⟩,
  ⟨240, 4, 1730995, 1994474, 95214892302, 91610899902⟩,
  ⟨246, 4, 1994475, 2258835, 0, 0⟩,
  ⟨239, 3, 2258836, 2702654, 378359171775, 375540872895⟩,
  ⟨203, 0, 2702655, 3480227, 0, 0⟩]

private theorem hst_11_6 : statsWU 270 75 31 = (336240, 51514080, 16181104, 9462555120) := by decide +kernel
private theorem hpr_11_6 : checkProfile yB_lit yT_lit pB_11 pT_11 6 7 3 row_11_6 = true :=
  checkProfile_of_stats yStats_276 hst_11_6 (by decide +kernel)

private def row_11_7 : List AQInterval := [
  ⟨232, 5, 871430, 1225092, 24390552204, 19720282149⟩,
  ⟨228, 4, 1225093, 1409297, 267934892302, 264261401692⟩,
  ⟨233, 4, 1409298, 1653249, 213590885509, 209917394899⟩,
  ⟨239, 4, 1653250, 1954544, 92062899108, 88482083508⟩,
  ⟨245, 4, 1954545, 2203947, 40870885509, 37266893109⟩,
  ⟨251, 4, 2203948, 2426519, 0, 0⟩,
  ⟨240, 3, 2426520, 2753411, 321927182001, 319164507441⟩,
  ⟨227, 1, 2753412, 3480227, 0, 0⟩]

private theorem hst_11_7 : statsWU 269 75 31 = (334800, 51125280, 16110240, 9357579120) := by decide +kernel
private theorem hpr_11_7 : checkProfile yB_lit yT_lit pB_11 pT_11 7 7 3 row_11_7 = true :=
  checkProfile_of_stats yStats_276 hst_11_7 (by decide +kernel)

private def row_11_8 : List AQInterval := [
  ⟨235, 5, 999211, 1300268, 0, 0⟩,
  ⟨231, 4, 1300269, 1570419, 207230899108, 203603742784⟩,
  ⟨237, 4, 1570420, 1841191, 155990885509, 152340571699⟩,
  ⟨243, 4, 1841192, 2130920, 34462899108, 30905260308⟩,
  ⟨250, 4, 2130921, 2391521, 0, 0⟩,
  ⟨255, 4, 2391522, 2541210, 0, 0⟩,
  ⟨240, 3, 2541211, 2729062, 260719197390, 258030688590⟩,
  ⟨217, 1, 2729063, 3480227, 0, 0⟩]

private theorem hst_11_8 : statsWU 268 75 31 = (333360, 50737920, 16039376, 9253379280) := by decide +kernel
private theorem hpr_11_8 : checkProfile yB_lit yT_lit pB_11 pT_11 8 7 3 row_11_8 = true :=
  checkProfile_of_stats yStats_276 hst_11_8 (by decide +kernel)

private def row_11_9 : List AQInterval := [
  ⟨240, 5, 1126992, 1369145, 0, 0⟩,
  ⟨232, 4, 1369146, 1608023, 210246892302, 206596613901⟩,
  ⟨238, 4, 1608024, 1873968, 159126878730, 155453481471⟩,
  ⟨244, 4, 1873969, 2164002, 37606892302, 34026079921⟩,
  ⟨250, 4, 2164003, 2388592, 0, 0⟩,
  ⟨255, 4, 2388593, 2537972, 0, 0⟩,
  ⟨247, 3, 2537973, 3093593, 296839161585, 294020862705⟩,
  ⟨239, 2, 3093594, 3480227, 0, 0⟩]

private theorem hst_11_9 : statsWU 267 75 31 = (331920, 50352000, 15968512, 9149952720) := by decide +kernel
private theorem hpr_11_9 : checkProfile yB_lit yT_lit pB_11 pT_11 9 7 3 row_11_9 = true :=
  checkProfile_of_stats yStats_276 hst_11_9 (by decide +kernel)

private def row_11_10 : List AQInterval := [
  ⟨234, 4, 1254773, 1620913, 285518851780, 281707845490⟩,
  ⟨238, 4, 1620914, 1907518, 88990905925, 85433270344⟩,
  ⟨244, 4, 1907519, 2161297, 37582892302, 34002089578⟩,
  ⟨250, 4, 2161298, 2385685, 0, 0⟩,
  ⟨255, 4, 2385686, 2534760, 0, 0⟩,
  ⟨242, 3, 2534761, 2765533, 270759187125, 268033595445⟩,
  ⟨248, 3, 2765534, 3169812, 240119171775, 237356497215⟩,
  ⟨202, 0, 3169813, 3480227, 0, 0⟩]

private theorem hst_11_10 : statsWU 266 75 31 = (330480, 49967520, 15897648, 9047296560) := by decide +kernel
private theorem hpr_11_10 : checkProfile yB_lit yT_lit pB_11 pT_11 10 7 3 row_11_10 = true :=
  checkProfile_of_stats yStats_276 hst_11_10 (by decide +kernel)

private def row_11_11 : List AQInterval := [
  ⟨237, 4, 1382554, 1780969, 224886858490, 221121848491⟩,
  ⟨241, 4, 1780970, 2016762, 98158885509, 94531841850⟩,
  ⟨247, 4, 2016763, 2280993, 0, 0⟩,
  ⟨253, 4, 2280994, 2475842, 0, 0⟩,
  ⟨254, 4, 2475843, 2504371, 0, 0⟩,
  ⟨256, 4, 2504372, 2555834, 0, 0⟩,
  ⟨244, 3, 2555835, 2862048, 280991176884, 278228502324⟩,
  ⟨249, 3, 2862049, 3190979, 245399166675, 242617950675⟩,
  ⟨255, 3, 3190980, 3480227, 153239166675, 150495033555⟩]

private theorem hst_11_11 : statsWU 265 75 31 = (329040, 49584480, 15826784, 8945407920) := by decide +kernel
private theorem hpr_11_11 : checkProfile yB_lit yT_lit pB_11 pT_11 11 7 3 row_11_11 = true :=
  checkProfile_of_stats yStats_276 hst_11_11 (by decide +kernel)

private def row_11_12 : List AQInterval := [
  ⟨240, 4, 1510335, 1933146, 164262865219, 160543909453⟩,
  ⟨245, 4, 1933147, 2190571, 40558885509, 36955018650⟩,
  ⟨251, 4, 2190572, 2411852, 0, 0⟩,
  ⟨256, 4, 2411853, 2552320, 0, 0⟩,
  ⟨244, 3, 2552321, 2844654, 280991176884, 278228502324⟩,
  ⟨249, 3, 2844655, 3173387, 245399166675, 242617950675⟩,
  ⟨254, 3, 3173388, 3480227, 147959171775, 145233580095⟩]

private theorem hst_11_12 : statsWU 264 75 31 = (327600, 49202880, 15755920, 8844283920) := by decide +kernel
private theorem hpr_11_12 : checkProfile yB_lit yT_lit pB_11 pT_11 12 7 3 row_11_12 = true :=
  checkProfile_of_stats yStats_276 hst_11_12 (by decide +kernel)

private def row_11_13 : List AQInterval := [
  ⟨243, 4, 1638116, 2078653, 103646871966, 99974025156⟩,
  ⟨248, 4, 2078654, 2310255, 0, 0⟩,
  ⟨254, 4, 2310256, 2497478, 0, 0⟩,
  ⟨258, 4, 2497479, 2588776, 0, 0⟩,
  ⟨242, 3, 2588777, 2699313, 270759187125, 268033595445⟩,
  ⟨246, 3, 2699314, 3009844, 229767182001, 227041590321⟩,
  ⟨251, 3, 3009845, 3324064, 194039171775, 191295038655⟩,
  ⟨257, 3, 3324065, 3480227, 101879171775, 99172121535⟩]

private theorem hst_11_13 : statsWU 263 75 31 = (326160, 48822720, 15685056, 8743921680) := by decide +kernel
private theorem hpr_11_13 : checkProfile yB_lit yT_lit pB_11 pT_11 13 7 3 row_11_13 = true :=
  checkProfile_of_stats yStats_276 hst_11_13 (by decide +kernel)

private def row_11_14 : List AQInterval := [
  ⟨246, 4, 1765897, 2166644, 111670851780, 107929797579⟩,
  ⟨250, 4, 2166645, 2374133, 0, 0⟩,
  ⟨255, 4, 2374134, 2520858, 0, 0⟩,
  ⟨258, 4, 2520859, 2584376, 0, 0⟩,
  ⟨242, 3, 2584377, 2689315, 270759187125, 268033595445⟩,
  ⟨246, 3, 2689316, 2945229, 291447166675, 288647422111⟩,
  ⟨250, 3, 2945230, 3270625, 188831176884, 186105585204⟩,
  ⟨256, 3, 3270626, 3480227, 96671176884, 93982668084⟩]

private theorem hst_11_14 : statsWU 262 75 31 = (324720, 48444000, 15614192, 8644318320) := by decide +kernel
private theorem hpr_11_14 : checkProfile yB_lit yT_lit pB_11 pT_11 14 7 3 row_11_14 = true :=
  checkProfile_of_stats yStats_276 hst_11_14 (by decide +kernel)

private def row_11_15 : List AQInterval := [
  ⟨249, 4, 1893678, 2306947, 51198858490, 47503736200⟩,
  ⟨254, 4, 2306948, 2490292, 0, 0⟩,
  ⟨256, 4, 2490293, 2541247, 0, 0⟩,
  ⟨258, 4, 2541248, 2579880, 0, 0⟩,
  ⟨244, 3, 2579881, 2825745, 280983176884, 278220505543⟩,
  ⟨248, 3, 2825746, 3109704, 240111171775, 237348500434⟩,
  ⟨253, 3, 3109705, 3463933, 142751176884, 140044126644⟩,
  ⟨259, 3, 3463934, 3480227, 50591176884, 47921209524⟩]

private theorem hst_11_15 : statsWU 261 75 31 = (323280, 48066720, 15543328, 8545470960) := by decide +kernel
private theorem hpr_11_15 : checkProfile yB_lit yT_lit pB_11 pT_11 15 7 3 row_11_15 = true :=
  checkProfile_of_stats yStats_276 hst_11_15 (by decide +kernel)

private def row_11_16 : List AQInterval := [
  ⟨252, 4, 2021459, 2429905, 0, 0⟩,
  ⟨256, 4, 2429906, 2536621, 0, 0⟩,
  ⟨259, 4, 2536622, 2587977, 0, 0⟩,
  ⟨244, 3, 2587978, 2819604, 280959176884, 278196515200⟩,
  ⟨248, 3, 2819605, 3105134, 240087171775, 237324510091⟩,
  ⟨253, 3, 3105135, 3460093, 142751176884, 140044126644⟩,
  ⟨259, 3, 3460094, 3480227, 50591176884, 47921209524⟩]

private theorem hst_11_16 : statsWU 260 75 31 = (321840, 47690880, 15472464, 8447376720) := by decide +kernel
private theorem hpr_11_16 : checkProfile yB_lit yT_lit pB_11 pT_11 16 7 3 row_11_16 = true :=
  checkProfile_of_stats yStats_276 hst_11_16 (by decide +kernel)

private def row_11_17 : List AQInterval := [
  ⟨255, 4, 2149240, 2507970, 0, 0⟩,
  ⟨258, 4, 2507971, 2570267, 0, 0⟩,
  ⟨244, 3, 2570268, 2812289, 280911176884, 278148534514⟩,
  ⟨248, 3, 2812290, 3100634, 240039171775, 237276529405⟩,
  ⟨253, 3, 3100635, 3456297, 142751176884, 140044126644⟩,
  ⟨259, 3, 3456298, 3480227, 50591176884, 47921209524⟩]

private theorem hst_11_17 : statsWU 259 75 31 = (320400, 47316480, 15401600, 8350032720) := by decide +kernel
private theorem hpr_11_17 : checkProfile yB_lit yT_lit pB_11 pT_11 17 7 3 row_11_17 = true :=
  checkProfile_of_stats yStats_276 hst_11_17 (by decide +kernel)

private def row_11_18 : List AQInterval := [
  ⟨258, 4, 2277021, 2564264, 0, 0⟩,
  ⟨244, 3, 2564265, 2805064, 280823176884, 278060569923⟩,
  ⟨248, 3, 2805065, 3095997, 239951171775, 237188564814⟩,
  ⟨253, 3, 3095998, 3452305, 142743176884, 140036129863⟩,
  ⟨259, 3, 3452306, 3480227, 50591176884, 47921209524⟩]

private theorem hst_11_18 : statsWU 258 75 31 = (318960, 46943520, 15330736, 8253436080) := by decide +kernel
private theorem hpr_11_18 : checkProfile yB_lit yT_lit pB_11 pT_11 18 7 3 row_11_18 = true :=
  checkProfile_of_stats yStats_276 hst_11_18 (by decide +kernel)

private def row_11_19 : List AQInterval := [
  ⟨261, 4, 2404802, 2571852, 0, 0⟩,
  ⟨244, 3, 2571853, 2797945, 280687176884, 277924624646⟩,
  ⟨248, 3, 2797946, 3091051, 239815171775, 237052619537⟩,
  ⟨253, 3, 3091052, 3448217, 142719176884, 140012139520⟩,
  ⟨259, 3, 3448218, 3480227, 50591176884, 47921209524⟩]

private theorem hst_11_19 : statsWU 257 75 31 = (317520, 46572000, 15259872, 8157583920) := by decide +kernel
private theorem hpr_11_19 : checkProfile yB_lit yT_lit pB_11 pT_11 19 7 3 row_11_19 = true :=
  checkProfile_of_stats yStats_276 hst_11_19 (by decide +kernel)

private def row_11_20 : List AQInterval := [
  ⟨244, 3, 2532583, 2790923, 280495176884, 277732701902⟩,
  ⟨248, 3, 2790924, 3086195, 239623171775, 236860696793⟩,
  ⟨253, 3, 3086196, 3444190, 142671176884, 139964158834⟩,
  ⟨259, 3, 3444191, 3480227, 50583176884, 47913212743⟩]

private theorem hst_11_20 : statsWU 256 75 31 = (316080, 46201920, 15189008, 8062473360) := by decide +kernel
private theorem hpr_11_20 : checkProfile yB_lit yT_lit pB_11 pT_11 20 7 3 row_11_20 = true :=
  checkProfile_of_stats yStats_276 hst_11_20 (by decide +kernel)

private def row_11_21 : List AQInterval := [
  ⟨247, 3, 2660364, 2957902, 294767161585, 291949696426⟩,
  ⟨251, 3, 2957903, 3291049, 193543171775, 190799238233⟩,
  ⟨256, 3, 3291050, 3480227, 96591176884, 93902700274⟩]

private theorem hst_11_21 : statsWU 255 75 31 = (314640, 45833280, 15118144, 7968101520) := by decide +kernel
private theorem hpr_11_21 : checkProfile yB_lit yT_lit pB_11 pT_11 21 7 3 row_11_21 = true :=
  checkProfile_of_stats yStats_276 hst_11_21 (by decide +kernel)

private def row_11_22 : List AQInterval := [
  ⟨249, 3, 2788145, 3128159, 243863166675, 241082568723⟩,
  ⟨253, 3, 3128160, 3436346, 142447176884, 139740248966⟩,
  ⟨259, 3, 3436347, 3480227, 50511176884, 47841241714⟩]

private theorem hst_11_22 : statsWU 254 75 31 = (313200, 45466080, 15047280, 7874465520) := by decide +kernel
private theorem hpr_11_22 : checkProfile yB_lit yT_lit pB_11 pT_11 22 7 3 row_11_22 = true :=
  checkProfile_of_stats yStats_276 hst_11_22 (by decide +kernel)

private def row_11_23 : List AQInterval := [
  ⟨251, 3, 2915926, 3282804, 192935171775, 190191482877⟩,
  ⟨256, 3, 3282805, 3480227, 96367176884, 93678790406⟩]

private theorem hst_11_23 : statsWU 253 75 31 = (311760, 45100320, 14976416, 7781562480) := by decide +kernel
private theorem hpr_11_23 : checkProfile yB_lit yT_lit pB_11 pT_11 23 7 3 row_11_23 = true :=
  checkProfile_of_stats yStats_276 hst_11_23 (by decide +kernel)

private def row_11_24 : List AQInterval := [
  ⟨254, 3, 3043707, 3413621, 206639156506, 203840802550⟩,
  ⟨258, 3, 3413622, 3480227, 45279182001, 42627823680⟩]

private theorem hst_11_24 : statsWU 252 75 31 = (310320, 44736000, 14905552, 7689389520) := by decide +kernel
private theorem hpr_11_24 : checkProfile yB_lit yT_lit pB_11 pT_11 24 7 3 row_11_24 = true :=
  checkProfile_of_stats yStats_276 hst_11_24 (by decide +kernel)

private def row_11_25 : List AQInterval := [
  ⟨256, 3, 3171488, 3480227, 155879161585, 153117581485⟩]

private theorem hst_11_25 : statsWU 251 75 31 = (308880, 44373120, 14834688, 7597943760) := by decide +kernel
private theorem hpr_11_25 : checkProfile yB_lit yT_lit pB_11 pT_11 25 7 3 row_11_25 = true :=
  checkProfile_of_stats yStats_276 hst_11_25 (by decide +kernel)

private def group11 : List (ℕ × List AQInterval) := [(4, row_11_4), (5, row_11_5), (6, row_11_6), (7, row_11_7), (8, row_11_8), (9, row_11_9), (10, row_11_10), (11, row_11_11), (12, row_11_12), (13, row_11_13), (14, row_11_14), (15, row_11_15), (16, row_11_16), (17, row_11_17), (18, row_11_18), (19, row_11_19), (20, row_11_20), (21, row_11_21), (22, row_11_22), (23, row_11_23), (24, row_11_24), (25, row_11_25)]

theorem group11_ok : checkGroup 7 3 group11 = true := by
  apply checkGroup_of_tables yTables_eq_lit hpT_11
  unfold group11
  refine checkGroup_go_cons rfl hpr_11_4 ?_
  refine checkGroup_go_cons rfl hpr_11_5 ?_
  refine checkGroup_go_cons rfl hpr_11_6 ?_
  refine checkGroup_go_cons rfl hpr_11_7 ?_
  refine checkGroup_go_cons rfl hpr_11_8 ?_
  refine checkGroup_go_cons rfl hpr_11_9 ?_
  refine checkGroup_go_cons rfl hpr_11_10 ?_
  refine checkGroup_go_cons rfl hpr_11_11 ?_
  refine checkGroup_go_cons rfl hpr_11_12 ?_
  refine checkGroup_go_cons rfl hpr_11_13 ?_
  refine checkGroup_go_cons rfl hpr_11_14 ?_
  refine checkGroup_go_cons rfl hpr_11_15 ?_
  refine checkGroup_go_cons rfl hpr_11_16 ?_
  refine checkGroup_go_cons rfl hpr_11_17 ?_
  refine checkGroup_go_cons rfl hpr_11_18 ?_
  refine checkGroup_go_cons rfl hpr_11_19 ?_
  refine checkGroup_go_cons rfl hpr_11_20 ?_
  refine checkGroup_go_cons rfl hpr_11_21 ?_
  refine checkGroup_go_cons rfl hpr_11_22 ?_
  refine checkGroup_go_cons rfl hpr_11_23 ?_
  refine checkGroup_go_cons rfl hpr_11_24 ?_
  refine checkGroup_go_cons rfl hpr_11_25 ?_
  exact checkGroup_go_nil


end Koala7000.Anchor25QCert
