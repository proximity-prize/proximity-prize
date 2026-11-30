import ProximityPrize.SubmissionBinaryLower.Live6402_124
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source133 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 133); cell pair.1 pair.2 49 box
def w2015 : Weights := [(13,(314053556566830637771175389/6950935298079609375)),(45,(314053556566830637771175389/27803741192318437500)),(49,(314053556566830637771175389/6950935298079609375)),(65,(314053556566830637771175389/27803741192318437500)),(66,(314053556566830637771175389/27803741192318437500)),(67,(27084645148085272022613399777/37071654923091250000)),(79,(314053556566830637771175389/27803741192318437500)),(81,(314053556566830637771175389/6950935298079609375)),(83,(314053556566830637771175389/27803741192318437500)),(99,(21072657884931/7225000))]
def w2016 : Weights := [(13,(50121303731769995512590029587/1112149647692737500000)),(45,(50121303731769995512590029587/4448598590770950000000)),(49,(50121303731769995512590029587/1112149647692737500000)),(65,(50121303731769995512590029587/4448598590770950000000)),(66,(50121303731769995512590029587/4448598590770950000000)),(67,(1082952653522537345131269357439/1482866196923650000000)),(79,(50121303731769995512590029587/4448598590770950000000)),(81,(50121303731769995512590029587/1112149647692737500000)),(83,(50121303731769995512590029587/4448598590770950000000)),(99,(20627024037831/7225000))]
def w2017 : Weights := [(13,(209369037269889095474116926/2316978432693203125)),(45,(104684518634944547737058463/4633956865386406250)),(49,(209369037269889095474116926/2316978432693203125)),(65,(104684518634944547737058463/4633956865386406250)),(66,(104684518634944547737058463/4633956865386406250)),(67,(27084645156029235957333399777/18535827461545625000)),(79,(104684518634944547737058463/4633956865386406250)),(81,(209369037269889095474116926/2316978432693203125)),(83,(104684518634944547737058463/4633956865386406250)),(99,(21072657884931/3612500))]
def w2018 : Weights := [(13,(33456718095626822611215864981/370716549230912500000)),(45,(33456718095626822611215864981/1482866196923650000000)),(49,(33456718095626822611215864981/370716549230912500000)),(65,(33456718095626822611215864981/1482866196923650000000)),(66,(33456718095626822611215864981/1482866196923650000000)),(67,(2166339418913564673488055634371/1482866196923650000000)),(79,(33456718095626822611215864981/1482866196923650000000)),(81,(33456718095626822611215864981/370716549230912500000)),(83,(33456718095626822611215864981/1482866196923650000000)),(99,(20850334191981/3612500))]
theorem r133_0_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[0]) Binary6402Cover.boxes_89[0] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared252,⟨w1465,w1466,w2015,w2016⟩,by decide +kernel,prepared252_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_0_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[0]) Binary6402Cover.boxes_89[0] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared253,⟨w1465,w1466,w2017,w2018⟩,by decide +kernel,prepared253_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_1_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[1]) Binary6402Cover.boxes_89[1] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared254,⟨w1465,w1466,w1796,w1797⟩,by decide +kernel,prepared254_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_1_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[1]) Binary6402Cover.boxes_89[1] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared255,⟨w1465,w1466,w1798,w1799⟩,by decide +kernel,prepared255_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w2019 : Weights := [(13,(7062531653118374704439858000346235673/156004487281961907257344000000)),(35,(40272028264266351333/891289600000)),(45,(40272028264266351333/3565158400000)),(61,(40272028264266351333/891289600000)),(65,(40272028264266351333/3565158400000)),(66,(40272028264266351333/3565158400000)),(67,(214434739810745935434051/303038464000000)),(79,(40272028264266351333/3565158400000)),(81,(40272028264266351333/891289600000)),(83,(40272028264266351333/3565158400000)),(96,(230304786382371970065634811918225/9984287186045562064470016)),(99,(21058900040979/7225000))]
def w2020 : Weights := [(13,(56382979314021897705254315632933378161/1248035898255695258058752000000)),(35,(1606918892088116958417/35651584000000)),(45,(1606918892088116958417/142606336000000)),(61,(1606918892088116958417/35651584000000)),(65,(1606918892088116958417/142606336000000)),(66,(1606918892088116958417/142606336000000)),(67,(68592734008295703380547/96972308480000)),(79,(1606918892088116958417/142606336000000)),(81,(1606918892088116958417/35651584000000)),(83,(1606918892088116958417/142606336000000)),(96,(1841617118374635773805466548166697/79874297488364496515760128)),(99,(1212549421059/425000))]
def w2021 : Weights := [(13,(7062531731999529314411058000346235673/78002243640980953628672000000)),(35,(40272028264266351333/445644800000)),(45,(40272028264266351333/1782579200000)),(61,(40272028264266351333/445644800000)),(65,(40272028264266351333/1782579200000)),(66,(40272028264266351333/1782579200000)),(67,(214434739810745935434051/151519232000000)),(79,(40272028264266351333/1782579200000)),(81,(40272028264266351333/445644800000)),(83,(40272028264266351333/1782579200000)),(96,(230304791430765865103791611918225/4992143593022781032235008)),(99,(21058900040979/3612500))]
def w2022 : Weights := [(13,(112883493400206107561696473821358684701/1248035898255695258058752000000)),(35,(3217808793524255321853/35651584000000)),(45,(3217808793524255321853/142606336000000)),(61,(3217808793524255321853/35651584000000)),(65,(3217808793524255321853/142606336000000)),(66,(3217808793524255321853/142606336000000)),(67,(3430297728722753703622959/2424307712000000)),(79,(3217808793524255321853/142606336000000)),(81,(3217808793524255321853/35651584000000)),(83,(3217808793524255321853/142606336000000)),(96,(3684057307967038016505458075825013/79874297488364496515760128)),(99,(20836613248227/3612500))]
theorem r133_2_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[2]) Binary6402Cover.boxes_89[2] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared256,⟨w1465,w1466,w2019,w2020⟩,by decide +kernel,prepared256_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_2_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[2]) Binary6402Cover.boxes_89[2] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared257,⟨w1465,w1466,w2021,w2022⟩,by decide +kernel,prepared257_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_3_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[3]) Binary6402Cover.boxes_89[3] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared258,⟨w1465,w1466,w1804,w1805⟩,by decide +kernel,prepared258_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_3_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[3]) Binary6402Cover.boxes_89[3] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared259,⟨w1465,w1466,w1806,w1807⟩,by decide +kernel,prepared259_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_4_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[4]) Binary6402Cover.boxes_89[4] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared260,⟨w1465,w1466,w1808,w1809⟩,by decide +kernel,prepared260_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_4_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[4]) Binary6402Cover.boxes_89[4] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared261,⟨w1465,w1466,w1810,w1811⟩,by decide +kernel,prepared261_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_5_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[5]) Binary6402Cover.boxes_89[5] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared262,⟨w1465,w1466,w1812,w1813⟩,by decide +kernel,prepared262_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_5_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[5]) Binary6402Cover.boxes_89[5] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared263,⟨w1465,w1466,w1814,w1815⟩,by decide +kernel,prepared263_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_6_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[6]) Binary6402Cover.boxes_89[6] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared264,⟨w1465,w1466,w1816,w1817⟩,by decide +kernel,prepared264_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_6_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[6]) Binary6402Cover.boxes_89[6] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared265,⟨w1465,w1466,w1818,w1819⟩,by decide +kernel,prepared265_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_7_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[7]) Binary6402Cover.boxes_89[7] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared266,⟨w1820,w1466,w1821,w1822⟩,by decide +kernel,prepared266_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_7_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[7]) Binary6402Cover.boxes_89[7] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared267,⟨w1820,w1466,w1823,w1824⟩,by decide +kernel,prepared267_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w2023 : Weights := [(13,(1069389957989369592044741057/7582838506995937500)),(45,(1069389957989369592044741057/30331354027983750000)),(49,(1069389957989369592044741057/7582838506995937500)),(65,(1069389957989369592044741057/30331354027983750000)),(66,(1069389957989369592044741057/30331354027983750000)),(67,(1920897699356686230131877747/842537611888437500)),(79,(1069389957989369592044741057/30331354027983750000)),(81,(1069389957989369592044741057/7582838506995937500)),(83,(1069389957989369592044741057/30331354027983750000)),(99,(65773453340799/7225000))]
def w2024 : Weights := [(13,(8548152949372872048903713851/60662708055967500000)),(45,(8548152949372872048903713851/242650832223870000000)),(49,(8548152949372872048903713851/60662708055967500000)),(65,(8548152949372872048903713851/242650832223870000000)),(66,(8548152949372872048903713851/242650832223870000000)),(67,(61460875851089821226844107389/26961203580430000000)),(79,(8548152949372872048903713851/242650832223870000000)),(81,(8548152949372872048903713851/60662708055967500000)),(83,(8548152949372872048903713851/242650832223870000000)),(99,(16331950250667/1806250))]
def w2025 : Weights := [(13,(1069389957267191052524741057/3791419253497968750)),(45,(1069389957267191052524741057/15165677013991875000)),(49,(1069389957267191052524741057/3791419253497968750)),(65,(1069389957267191052524741057/15165677013991875000)),(66,(1069389957267191052524741057/15165677013991875000)),(67,(1920897699537230865011877747/421268805944218750)),(79,(1069389957267191052524741057/15165677013991875000)),(81,(1069389957267191052524741057/3791419253497968750)),(83,(1069389957267191052524741057/15165677013991875000)),(99,(65773453340799/3612500))]
def w2026 : Weights := [(13,(17103288023347896524136892367/60662708055967500000)),(45,(17103288023347896524136892367/242650832223870000000)),(49,(17103288023347896524136892367/60662708055967500000)),(65,(17103288023347896524136892367/242650832223870000000)),(66,(17103288023347896524136892367/242650832223870000000)),(67,(122929619620095879366466377873/26961203580430000000)),(79,(17103288023347896524136892367/242650832223870000000)),(81,(17103288023347896524136892367/60662708055967500000)),(83,(17103288023347896524136892367/242650832223870000000)),(99,(131102240845599/7225000))]
theorem r133_8_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[8]) Binary6402Cover.boxes_89[8] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared268,⟨w1465,w1500,w2023,w2024⟩,by decide +kernel,prepared268_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_8_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[8]) Binary6402Cover.boxes_89[8] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared269,⟨w1465,w1500,w2025,w2026⟩,by decide +kernel,prepared269_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_9_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[9]) Binary6402Cover.boxes_89[9] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared270,⟨w1465,w1500,w1829,w1830⟩,by decide +kernel,prepared270_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_9_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[9]) Binary6402Cover.boxes_89[9] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared271,⟨w1465,w1500,w1831,w1832⟩,by decide +kernel,prepared271_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_10_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[10]) Binary6402Cover.boxes_89[10] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared272,⟨w1465,w1500,w1833,w1834⟩,by decide +kernel,prepared272_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_10_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[10]) Binary6402Cover.boxes_89[10] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared273,⟨w1465,w1500,w1835,w1836⟩,by decide +kernel,prepared273_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_11_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[11]) Binary6402Cover.boxes_89[11] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared274,⟨w1465,w1500,w1837,w1838⟩,by decide +kernel,prepared274_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_11_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[11]) Binary6402Cover.boxes_89[11] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared275,⟨w1465,w1500,w1839,w1840⟩,by decide +kernel,prepared275_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_12_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[12]) Binary6402Cover.boxes_89[12] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared276,⟨w1465,w1500,w1841,w1842⟩,by decide +kernel,prepared276_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_12_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[12]) Binary6402Cover.boxes_89[12] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared277,⟨w1465,w1500,w1843,w1844⟩,by decide +kernel,prepared277_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_13_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[13]) Binary6402Cover.boxes_89[13] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared278,⟨w1465,w1500,w1845,w1846⟩,by decide +kernel,prepared278_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_13_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[13]) Binary6402Cover.boxes_89[13] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared279,⟨w1465,w1500,w1847,w1848⟩,by decide +kernel,prepared279_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_14_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[14]) Binary6402Cover.boxes_89[14] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared280,⟨w1465,w1500,w1849,w1850⟩,by decide +kernel,prepared280_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_14_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[14]) Binary6402Cover.boxes_89[14] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared281,⟨w1465,w1500,w1851,w1852⟩,by decide +kernel,prepared281_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_15_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[15]) Binary6402Cover.boxes_89[15] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared282,⟨w1465,w1500,w1853,w1854⟩,by decide +kernel,prepared282_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_15_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[15]) Binary6402Cover.boxes_89[15] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared283,⟨w1465,w1500,w1855,w1856⟩,by decide +kernel,prepared283_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_16_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[16]) Binary6402Cover.boxes_89[16] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared284,⟨w1465,w1500,w1857,w1858⟩,by decide +kernel,prepared284_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_16_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[16]) Binary6402Cover.boxes_89[16] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared285,⟨w1465,w1500,w1859,w1860⟩,by decide +kernel,prepared285_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_17_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[17]) Binary6402Cover.boxes_89[17] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared286,⟨w1820,w1500,w1861,w1862⟩,by decide +kernel,prepared286_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_17_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[17]) Binary6402Cover.boxes_89[17] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared287,⟨w1820,w1500,w1863,w1864⟩,by decide +kernel,prepared287_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w2027 : Weights := [(13,(406544283295093985760544609649/3121715550893940000000)),(45,(406544283295093985760544609649/12486862203575760000000)),(49,(406544283295093985760544609649/3121715550893940000000)),(65,(406544283295093985760544609649/12486862203575760000000)),(66,(406544283295093985760544609649/12486862203575760000000)),(67,(2920277358118283438342068848751/1387429133730640000000)),(79,(406544283295093985760544609649/12486862203575760000000)),(81,(406544283295093985760544609649/3121715550893940000000)),(83,(406544283295093985760544609649/12486862203575760000000))]
def w2028 : Weights := [(13,(405995543093496758516497882871/3121715550893940000000)),(45,(405995543093496758516497882871/12486862203575760000000)),(49,(405995543093496758516497882871/3121715550893940000000)),(65,(405995543093496758516497882871/12486862203575760000000)),(66,(405995543093496758516497882871/12486862203575760000000)),(67,(2919660763004995598603860817369/1387429133730640000000)),(79,(405995543093496758516497882871/12486862203575760000000)),(81,(405995543093496758516497882871/3121715550893940000000)),(83,(405995543093496758516497882871/12486862203575760000000))]
def w2029 : Weights := [(13,(90343173974891393606408967421/346857283432660000000)),(45,(90343173974891393606408967421/1387429133730640000000)),(49,(90343173974891393606408967421/346857283432660000000)),(65,(90343173974891393606408967421/1387429133730640000000)),(66,(90343173974891393606408967421/1387429133730640000000)),(67,(449273439633825296062829382807/106725317979280000000)),(79,(90343173974891393606408967421/1387429133730640000000)),(81,(90343173974891393606408967421/346857283432660000000)),(83,(90343173974891393606408967421/1387429133730640000000))]
def w2030 : Weights := [(13,(12897476829702646089721741629/49551040490380000000)),(45,(12897476829702646089721741629/198204161961520000000)),(49,(12897476829702646089721741629/49551040490380000000)),(65,(12897476829702646089721741629/198204161961520000000)),(66,(12897476829702646089721741629/198204161961520000000)),(67,(834277069289978026307529128859/198204161961520000000)),(79,(12897476829702646089721741629/198204161961520000000)),(81,(12897476829702646089721741629/49551040490380000000)),(83,(12897476829702646089721741629/198204161961520000000))]
theorem r133_18_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[18]) Binary6402Cover.boxes_89[18] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared288,⟨w1465,w1500,w2027,w2028⟩,by decide +kernel,prepared288_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_18_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[18]) Binary6402Cover.boxes_89[18] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared289,⟨w1465,w1500,w2029,w2030⟩,by decide +kernel,prepared289_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_19_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[19]) Binary6402Cover.boxes_89[19] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared290,⟨w1465,w1500,w1869,w1870⟩,by decide +kernel,prepared290_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_19_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[19]) Binary6402Cover.boxes_89[19] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared291,⟨w1465,w1500,w1871,w1872⟩,by decide +kernel,prepared291_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_20_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[20]) Binary6402Cover.boxes_89[20] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared292,⟨w1465,w1500,w1873,w1874⟩,by decide +kernel,prepared292_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_20_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[20]) Binary6402Cover.boxes_89[20] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared293,⟨w1465,w1500,w1875,w1876⟩,by decide +kernel,prepared293_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_21_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[21]) Binary6402Cover.boxes_89[21] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared294,⟨w1465,w1500,w1877,w1878⟩,by decide +kernel,prepared294_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_21_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[21]) Binary6402Cover.boxes_89[21] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared295,⟨w1465,w1500,w1879,w1880⟩,by decide +kernel,prepared295_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_22_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[22]) Binary6402Cover.boxes_89[22] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared296,⟨w1465,w1500,w1881,w1882⟩,by decide +kernel,prepared296_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_22_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[22]) Binary6402Cover.boxes_89[22] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared297,⟨w1465,w1500,w1883,w1884⟩,by decide +kernel,prepared297_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_23_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[23]) Binary6402Cover.boxes_89[23] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared298,⟨w1465,w1500,w1885,w1886⟩,by decide +kernel,prepared298_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_23_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[23]) Binary6402Cover.boxes_89[23] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared299,⟨w1465,w1500,w1887,w1888⟩,by decide +kernel,prepared299_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_24_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[24]) Binary6402Cover.boxes_89[24] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared300,⟨w1465,w1500,w1889,w1890⟩,by decide +kernel,prepared300_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_24_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[24]) Binary6402Cover.boxes_89[24] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared301,⟨w1465,w1500,w1891,w1892⟩,by decide +kernel,prepared301_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_25_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[25]) Binary6402Cover.boxes_89[25] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared302,⟨w1465,w1500,w1893,w1894⟩,by decide +kernel,prepared302_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_25_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[25]) Binary6402Cover.boxes_89[25] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared303,⟨w1465,w1500,w1895,w1896⟩,by decide +kernel,prepared303_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_26_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[26]) Binary6402Cover.boxes_89[26] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared304,⟨w1465,w1500,w1897,w1898⟩,by decide +kernel,prepared304_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_26_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[26]) Binary6402Cover.boxes_89[26] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared305,⟨w1465,w1500,w1899,w1900⟩,by decide +kernel,prepared305_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_27_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[27]) Binary6402Cover.boxes_89[27] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared306,⟨w1465,w1500,w1901,w1902⟩,by decide +kernel,prepared306_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_27_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[27]) Binary6402Cover.boxes_89[27] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared307,⟨w1465,w1500,w1903,w1904⟩,by decide +kernel,prepared307_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_28_1 : Receipt 49 (source133 Binary6402Cover.boxes_89[28]) Binary6402Cover.boxes_89[28] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared308,⟨w1820,w1500,w1905,w1906⟩,by decide +kernel,prepared308_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r133_28_2 : Receipt 49 (source133 Binary6402Cover.boxes_89[28]) Binary6402Cover.boxes_89[28] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared309,⟨w1820,w1500,w1907,w1908⟩,by decide +kernel,prepared309_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank133_1 (i : Fin Binary6402Cover.boxes_89.size) : Receipt 49 (source133 Binary6402Cover.boxes_89[i]) Binary6402Cover.boxes_89[i] 1 3200000000000000000 (1/100) := by
  change Fin 29 at i
  fin_cases i
  · exact r133_0_1
  · exact r133_1_1
  · exact r133_2_1
  · exact r133_3_1
  · exact r133_4_1
  · exact r133_5_1
  · exact r133_6_1
  · exact r133_7_1
  · exact r133_8_1
  · exact r133_9_1
  · exact r133_10_1
  · exact r133_11_1
  · exact r133_12_1
  · exact r133_13_1
  · exact r133_14_1
  · exact r133_15_1
  · exact r133_16_1
  · exact r133_17_1
  · exact r133_18_1
  · exact r133_19_1
  · exact r133_20_1
  · exact r133_21_1
  · exact r133_22_1
  · exact r133_23_1
  · exact r133_24_1
  · exact r133_25_1
  · exact r133_26_1
  · exact r133_27_1
  · exact r133_28_1
theorem bank133_2 (i : Fin Binary6402Cover.boxes_89.size) : Receipt 49 (source133 Binary6402Cover.boxes_89[i]) Binary6402Cover.boxes_89[i] 2 6400000000000000000 (1/100) := by
  change Fin 29 at i
  fin_cases i
  · exact r133_0_2
  · exact r133_1_2
  · exact r133_2_2
  · exact r133_3_2
  · exact r133_4_2
  · exact r133_5_2
  · exact r133_6_2
  · exact r133_7_2
  · exact r133_8_2
  · exact r133_9_2
  · exact r133_10_2
  · exact r133_11_2
  · exact r133_12_2
  · exact r133_13_2
  · exact r133_14_2
  · exact r133_15_2
  · exact r133_16_2
  · exact r133_17_2
  · exact r133_18_2
  · exact r133_19_2
  · exact r133_20_2
  · exact r133_21_2
  · exact r133_22_2
  · exact r133_23_2
  · exact r133_24_2
  · exact r133_25_2
  · exact r133_26_2
  · exact r133_27_2
  · exact r133_28_2
end Binary6402Live
