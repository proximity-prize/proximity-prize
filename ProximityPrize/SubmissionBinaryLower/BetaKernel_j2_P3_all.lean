import ProximityPrize.SubmissionBinaryLower.BetaKernel_j2_P3_4_0
set_option Elab.async false

-- merged module BetaKernel_j2_P3_6_0
section Merged_BetaKernel_j2_P3_6_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case6_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_0 i = true → Holds x i
private def b0w : Weights := [(3,57358525339500),(6,660770211911040),(7,393792348512640),(9,mw253),(12,mw254),(13,mw255),(14,10428822789000),(16,mw246),(17,mw256),(18,mw257),(23,mw257),(24,mw256),(25,947771415064320),(29,mw206),(30,607374639231360)]
private def b0wq : List (ℤ × Form) := [(57358525339500,RowTable.r3.form),(660770211911040,RowTable.r6.form),(393792348512640,RowTable.r7.form),(mw253,RowTable.r9.form),(mw254,RowTable.r12.form),(mw255,RowTable.r13.form),(10428822789000,RowTable.r14.form),(mw246,RowTable.r16.form),(mw256,RowTable.r17.form),(mw257,RowTable.r18.form),(mw257,RowTable.r23.form),(mw256,RowTable.r24.form),(947771415064320,RowTable.r25.form),(mw206,RowTable.r29.form),(607374639231360,RowTable.r30.form)]
private theorem b0w_scan_active6_0 : scanOk active6_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active6_0 : valid rows active6_0 b0w = true := (scan_valid_pairs rows active6_0 b0w b0wq b0w_scan_active6_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active6_0 b0w b0wq b0w_scan_active6_0).2
private def b1w : Weights := [(32,256966193520960),(35,mw255),(37,400466795097600),(39,mw255),(40,8102830095360),(41,mw258),(42,350408445710400),(43,507257940456960),(44,mw258),(48,52543484302848),(49,280326756568320),(50,mw257),(54,mw255),(55,mw253),(57,mw164),(63,13348893169920)]
private def b1wq : List (ℤ × Form) := [(256966193520960,RowTable.r32.form),(mw255,RowTable.r35.form),(400466795097600,RowTable.r37.form),(mw255,RowTable.r39.form),(8102830095360,RowTable.r40.form),(mw258,RowTable.r41.form),(350408445710400,RowTable.r42.form),(507257940456960,RowTable.r43.form),(mw258,RowTable.r44.form),(52543484302848,RowTable.r48.form),(280326756568320,RowTable.r49.form),(mw257,RowTable.r50.form),(mw255,RowTable.r54.form),(mw253,RowTable.r55.form),(mw164,RowTable.r57.form),(13348893169920,RowTable.r63.form)]
private theorem b1w_scan_active6_0 : scanOk active6_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active6_0 : valid rows active6_0 b1w = true := (scan_valid_pairs rows active6_0 b1w b1wq b1w_scan_active6_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active6_0 b1w b1wq b1w_scan_active6_0).2
private def b2w : Weights := [(65,280326756568320),(67,17937575197080),(69,287001203153280),(75,mw256),(76,307024542908160),(77,mw3),(79,134879441404400),(80,29200703809200),(81,674119105080960),(82,387117901927680),(83,413815688267520),(84,507257940456960),(86,mw259),(88,680793551665920),(90,mw33),(93,19069847385600),(94,mw159)]
private def b2wq : List (ℤ × Form) := [(280326756568320,RowTable.r65.form),(17937575197080,RowTable.r67.form),(287001203153280,RowTable.r69.form),(mw256,RowTable.r75.form),(307024542908160,RowTable.r76.form),(mw3,RowTable.r77.form),(134879441404400,RowTable.r79.form),(29200703809200,RowTable.r80.form),(674119105080960,RowTable.r81.form),(387117901927680,RowTable.r82.form),(413815688267520,RowTable.r83.form),(507257940456960,RowTable.r84.form),(mw259,RowTable.r86.form),(680793551665920,RowTable.r88.form),(mw33,RowTable.r90.form),(19069847385600,RowTable.r93.form),(mw159,RowTable.r94.form)]
private theorem b2w_scan_active6_0 : scanOk active6_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active6_0 : valid rows active6_0 b2w = true := (scan_valid_pairs rows active6_0 b2w b2wq b2w_scan_active6_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active6_0 b2w b2wq b2w_scan_active6_0).2
private def b3w : Weights := [(96,61738630910880),(97,380443455342720),(99,mw191),(102,253628970228480),(103,45767633725440),(104,mw260),(105,487234600702080),(108,720840231175680),(110,453862367777280),(111,75921829903920),(113,90105028896960),(119,17937575197080),(120,mw91),(122,mw255),(126,mw254)]
private def b3wq : List (ℤ × Form) := [(61738630910880,RowTable.r96.form),(380443455342720,RowTable.r97.form),(mw191,RowTable.r99.form),(253628970228480,RowTable.r102.form),(45767633725440,RowTable.r103.form),(mw260,RowTable.r104.form),(487234600702080,RowTable.r105.form),(720840231175680,RowTable.r108.form),(453862367777280,RowTable.r110.form),(75921829903920,RowTable.r111.form),(90105028896960,RowTable.r113.form),(17937575197080,RowTable.r119.form),(mw91,RowTable.r120.form),(mw255,RowTable.r122.form),(mw254,RowTable.r126.form)]
private theorem b3w_scan_active6_0 : scanOk active6_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active6_0 : valid rows active6_0 b3w = true := (scan_valid_pairs rows active6_0 b3w b3wq b3w_scan_active6_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active6_0 b3w b3wq b3w_scan_active6_0).2
private def b4w : Weights := [(134,mw261),(135,mw255),(140,493909047287040),(142,mw20),(143,mw91),(144,6674446584960),(146,320373436078080),(147,654095765326080),(150,54229878502800),(151,130986014229840),(152,34748407478400)]
private def b4wq : List (ℤ × Form) := [(mw261,RowTable.r134.form),(mw255,RowTable.r135.form),(493909047287040,RowTable.r140.form),(mw20,RowTable.r142.form),(mw91,RowTable.r143.form),(6674446584960,RowTable.r144.form),(320373436078080,RowTable.r146.form),(654095765326080,RowTable.r147.form),(54229878502800,RowTable.r150.form),(130986014229840,RowTable.r151.form),(34748407478400,RowTable.r152.form)]
private theorem b4w_scan_active6_0 : scanOk active6_0 rows.toList 0 b4w b4wq = true := by decide +kernel
private theorem b4w_valid_active6_0 : valid rows active6_0 b4w = true := (scan_valid_pairs rows active6_0 b4w b4wq b4w_scan_active6_0).1
private theorem b4wq_eq : pairs rows b4w = b4wq := (scan_valid_pairs rows active6_0 b4w b4wq b4w_scan_active6_0).2
private def b5w : Weights := [(160,220256737303680),(161,mw259),(166,65632058085440),(167,mw259),(170,734189124345600),(175,mw258),(178,mw261),(180,mw203),(181,mw254),(183,mw145),(185,mw253),(186,mw259),(187,881026949214720),(190,mw255),(191,226931183888640)]
private def b5wq : List (ℤ × Form) := [(220256737303680,RowTable.r160.form),(mw259,RowTable.r161.form),(65632058085440,RowTable.r166.form),(mw259,RowTable.r167.form),(734189124345600,RowTable.r170.form),(mw258,RowTable.r175.form),(mw261,RowTable.r178.form),(mw203,RowTable.r180.form),(mw254,RowTable.r181.form),(mw145,RowTable.r183.form),(mw253,RowTable.r185.form),(mw259,RowTable.r186.form),(881026949214720,RowTable.r187.form),(mw255,RowTable.r190.form),(226931183888640,RowTable.r191.form)]
private theorem b5w_scan_active6_0 : scanOk active6_0 rows.toList 0 b5w b5wq = true := by decide +kernel
private theorem b5w_valid_active6_0 : valid rows active6_0 b5w = true := (scan_valid_pairs rows active6_0 b5w b5wq b5w_scan_active6_0).1
private theorem b5wq_eq : pairs rows b5w = b5wq := (scan_valid_pairs rows active6_0 b5w b5wq b5w_scan_active6_0).2
private def b6w : Weights := [(193,mw257),(195,146837824869120),(196,mw255),(197,mw260),(199,480560154117120),(200,520606833626880),(201,640746872156160),(202,173535611208960),(203,347071222417920),(205,mw164),(207,mw255),(208,mw255),(210,620723532401280),(211,111796980298080),(212,mw255),(213,mw33),(216,mw203),(218,480560154117120),(219,78007594461720),(220,mw254),(221,mw260)]
private def b6wq : List (ℤ × Form) := [(mw257,RowTable.r193.form),(146837824869120,RowTable.r195.form),(mw255,RowTable.r196.form),(mw260,RowTable.r197.form),(480560154117120,RowTable.r199.form),(520606833626880,RowTable.r200.form),(640746872156160,RowTable.r201.form),(173535611208960,RowTable.r202.form),(347071222417920,RowTable.r203.form),(mw164,RowTable.r205.form),(mw255,RowTable.r207.form),(mw255,RowTable.r208.form),(620723532401280,RowTable.r210.form),(111796980298080,RowTable.r211.form),(mw255,RowTable.r212.form),(mw33,RowTable.r213.form),(mw203,RowTable.r216.form),(480560154117120,RowTable.r218.form),(78007594461720,RowTable.r219.form),(mw254,RowTable.r220.form),(mw260,RowTable.r221.form)]
private theorem b6w_scan_active6_0 : scanOk active6_0 rows.toList 0 b6w b6wq = true := by decide +kernel
private theorem b6w_valid_active6_0 : valid rows active6_0 b6w = true := (scan_valid_pairs rows active6_0 b6w b6wq b6w_scan_active6_0).1
private theorem b6wq_eq : pairs rows b6w = b6wq := (scan_valid_pairs rows active6_0 b6w b6wq b6w_scan_active6_0).2
private def b7w : Weights := [(224,574002406306560),(226,mw191),(228,10428822789000),(231,634072425571200),(232,mw260),(233,178541446147680),(234,280326756568320),(238,376271926227120),(241,mw262),(245,158518106392800),(246,37908770838015),(248,mw254),(251,mw25),(252,106791145359360),(253,mw255),(255,300350096323200)]
private def b7wq : List (ℤ × Form) := [(574002406306560,RowTable.r224.form),(mw191,RowTable.r226.form),(10428822789000,RowTable.r228.form),(634072425571200,RowTable.r231.form),(mw260,RowTable.r232.form),(178541446147680,RowTable.r233.form),(280326756568320,RowTable.r234.form),(376271926227120,RowTable.r238.form),(mw262,RowTable.r241.form),(158518106392800,RowTable.r245.form),(37908770838015,RowTable.r246.form),(mw254,RowTable.r248.form),(mw25,RowTable.r251.form),(106791145359360,RowTable.r252.form),(mw255,RowTable.r253.form),(300350096323200,RowTable.r255.form)]
private theorem b7w_scan_active6_0 : scanOk active6_0 rows.toList 0 b7w b7wq = true := by decide +kernel
private theorem b7w_valid_active6_0 : valid rows active6_0 b7w = true := (scan_valid_pairs rows active6_0 b7w b7wq b7w_scan_active6_0).1
private theorem b7wq_eq : pairs rows b7w = b7wq := (scan_valid_pairs rows active6_0 b7w b7wq b7w_scan_active6_0).2
private def b8w : Weights := [(256,mw260),(257,847654716289920),(259,mw255),(260,mw170),(262,317242969524096),(265,493909047287040),(266,640746872156160),(267,mw33),(268,mw145),(271,360420115587840),(273,380443455342720),(274,360420115587840),(275,mw254),(276,390455125220160),(278,mw255),(279,mw254),(280,90105028896960),(281,mw25),(282,28366397986080),(284,mw255),(285,mw256),(286,350408445710400),(287,7281214456320)]
private def b8wq : List (ℤ × Form) := [(mw260,RowTable.r256.form),(847654716289920,RowTable.r257.form),(mw255,RowTable.r259.form),(mw170,RowTable.r260.form),(317242969524096,RowTable.r262.form),(493909047287040,RowTable.r265.form),(640746872156160,RowTable.r266.form),(mw33,RowTable.r267.form),(mw145,RowTable.r268.form),(360420115587840,RowTable.r271.form),(380443455342720,RowTable.r273.form),(360420115587840,RowTable.r274.form),(mw254,RowTable.r275.form),(390455125220160,RowTable.r276.form),(mw255,RowTable.r278.form),(mw254,RowTable.r279.form),(90105028896960,RowTable.r280.form),(mw25,RowTable.r281.form),(28366397986080,RowTable.r282.form),(mw255,RowTable.r284.form),(mw256,RowTable.r285.form),(350408445710400,RowTable.r286.form),(7281214456320,RowTable.r287.form)]
private theorem b8w_scan_active6_0 : scanOk active6_0 rows.toList 0 b8w b8wq = true := by decide +kernel
private theorem b8w_valid_active6_0 : valid rows active6_0 b8w = true := (scan_valid_pairs rows active6_0 b8w b8wq b8w_scan_active6_0).1
private theorem b8wq_eq : pairs rows b8w = b8wq := (scan_valid_pairs rows active6_0 b8w b8wq b8w_scan_active6_0).2
private def b9w : Weights := [(290,29200703809200),(292,mw256),(294,30869315455440),(296,111379827386520),(297,mw263),(300,256966193520960),(303,407141241682560),(304,440513474607360),(307,293675649738240),(309,312864683670000),(316,mw145)]
private def b9wq : List (ℤ × Form) := [(29200703809200,RowTable.r290.form),(mw256,RowTable.r292.form),(30869315455440,RowTable.r294.form),(111379827386520,RowTable.r296.form),(mw263,RowTable.r297.form),(256966193520960,RowTable.r300.form),(407141241682560,RowTable.r303.form),(440513474607360,RowTable.r304.form),(293675649738240,RowTable.r307.form),(312864683670000,RowTable.r309.form),(mw145,RowTable.r316.form)]
private theorem b9w_scan_active6_0 : scanOk active6_0 rows.toList 0 b9w b9wq = true := by decide +kernel
private theorem b9w_valid_active6_0 : valid rows active6_0 b9w = true := (scan_valid_pairs rows active6_0 b9w b9wq b9w_scan_active6_0).1
private theorem b9wq_eq : pairs rows b9w = b9wq := (scan_valid_pairs rows active6_0 b9w b9wq b9w_scan_active6_0).2
private def b10w : Weights := [(321,347071222417920),(322,323710659370560),(323,mw191),(324,mw245),(325,29200703809200),(326,44635361536920),(328,76279389542400),(330,mw53),(332,9229508168265),(333,373769008757760),(334,mw56),(335,320373436078080),(337,61738630910880),(338,mw245),(339,mw245),(343,mw246),(345,41037417674715),(349,695254852600),(350,mw91)]
private def b10wq : List (ℤ × Form) := [(347071222417920,RowTable.r321.form),(323710659370560,RowTable.r322.form),(mw191,RowTable.r323.form),(mw245,RowTable.r324.form),(29200703809200,RowTable.r325.form),(44635361536920,RowTable.r326.form),(76279389542400,RowTable.r328.form),(mw53,RowTable.r330.form),(9229508168265,RowTable.r332.form),(373769008757760,RowTable.r333.form),(mw56,RowTable.r334.form),(320373436078080,RowTable.r335.form),(61738630910880,RowTable.r337.form),(mw245,RowTable.r338.form),(mw245,RowTable.r339.form),(mw246,RowTable.r343.form),(41037417674715,RowTable.r345.form),(695254852600,RowTable.r349.form),(mw91,RowTable.r350.form)]
private theorem b10w_scan_active6_0 : scanOk active6_0 rows.toList 0 b10w b10wq = true := by decide +kernel
private theorem b10w_valid_active6_0 : valid rows active6_0 b10w = true := (scan_valid_pairs rows active6_0 b10w b10wq b10w_scan_active6_0).1
private theorem b10wq_eq : pairs rows b10w = b10wq := (scan_valid_pairs rows active6_0 b10w b10wq b10w_scan_active6_0).2
private def b11w : Weights := [(354,151565557866800),(356,160186718039040),(357,mw264),(359,296178567207600),(362,mw259),(363,4449631056640),(365,mw258),(366,78007594461720),(369,237777159589200),(370,mw259),(373,160186718039040),(375,307024542908160),(376,mw255),(377,mw85),(379,194671358728000),(382,mw260),(383,420490134852480)]
private def b11wq : List (ℤ × Form) := [(151565557866800,RowTable.r354.form),(160186718039040,RowTable.r356.form),(mw264,RowTable.r357.form),(296178567207600,RowTable.r359.form),(mw259,RowTable.r362.form),(4449631056640,RowTable.r363.form),(mw258,RowTable.r365.form),(78007594461720,RowTable.r366.form),(237777159589200,RowTable.r369.form),(mw259,RowTable.r370.form),(160186718039040,RowTable.r373.form),(307024542908160,RowTable.r375.form),(mw255,RowTable.r376.form),(mw85,RowTable.r377.form),(194671358728000,RowTable.r379.form),(mw260,RowTable.r382.form),(420490134852480,RowTable.r383.form)]
private theorem b11w_scan_active6_0 : scanOk active6_0 rows.toList 0 b11w b11wq = true := by decide +kernel
private theorem b11w_valid_active6_0 : valid rows active6_0 b11w = true := (scan_valid_pairs rows active6_0 b11w b11wq b11w_scan_active6_0).1
private theorem b11wq_eq : pairs rows b11w = b11wq := (scan_valid_pairs rows active6_0 b11w b11wq b11w_scan_active6_0).2
private def b12w : Weights := [(385,30869315455440),(387,mw254),(388,mw258),(389,mw254),(392,440513474607360),(393,mw25),(394,56315643060600),(398,mw253),(401,mw159),(403,mw145),(404,mw159),(407,460536814362240),(408,mw192),(410,75921829903920),(413,106791145359360),(415,226931183888640)]
private def b12wq : List (ℤ × Form) := [(30869315455440,RowTable.r385.form),(mw254,RowTable.r387.form),(mw258,RowTable.r388.form),(mw254,RowTable.r389.form),(440513474607360,RowTable.r392.form),(mw25,RowTable.r393.form),(56315643060600,RowTable.r394.form),(mw253,RowTable.r398.form),(mw159,RowTable.r401.form),(mw145,RowTable.r403.form),(mw159,RowTable.r404.form),(460536814362240,RowTable.r407.form),(mw192,RowTable.r408.form),(75921829903920,RowTable.r410.form),(106791145359360,RowTable.r413.form),(226931183888640,RowTable.r415.form)]
private theorem b12w_scan_active6_0 : scanOk active6_0 rows.toList 0 b12w b12wq = true := by decide +kernel
private theorem b12w_valid_active6_0 : valid rows active6_0 b12w = true := (scan_valid_pairs rows active6_0 b12w b12wq b12w_scan_active6_0).1
private theorem b12wq_eq : pairs rows b12w = b12wq := (scan_valid_pairs rows active6_0 b12w b12wq b12w_scan_active6_0).2
private def b13w : Weights := [(416,667444658496000),(419,100116698774400),(420,46721126094720),(425,mw258),(426,119583834647200),(427,147254977780680),(431,480560154117120),(432,mw256),(435,350408445710400),(438,560653513136640),(439,213582290718720),(440,156849494746560),(445,mw257),(446,413815688267520)]
private def b13wq : List (ℤ × Form) := [(667444658496000,RowTable.r416.form),(100116698774400,RowTable.r419.form),(46721126094720,RowTable.r420.form),(mw258,RowTable.r425.form),(119583834647200,RowTable.r426.form),(147254977780680,RowTable.r427.form),(480560154117120,RowTable.r431.form),(mw256,RowTable.r432.form),(350408445710400,RowTable.r435.form),(560653513136640,RowTable.r438.form),(213582290718720,RowTable.r439.form),(156849494746560,RowTable.r440.form),(mw257,RowTable.r445.form),(413815688267520,RowTable.r446.form)]
private theorem b13w_scan_active6_0 : scanOk active6_0 rows.toList 0 b13w b13wq = true := by decide +kernel
private theorem b13w_valid_active6_0 : valid rows active6_0 b13w = true := (scan_valid_pairs rows active6_0 b13w b13wq b13w_scan_active6_0).1
private theorem b13wq_eq : pairs rows b13w = b13wq := (scan_valid_pairs rows active6_0 b13w b13wq b13w_scan_active6_0).2
private def b14w : Weights := [(448,19467135872800),(451,447187921192320),(452,36153252335200),(454,747538017515520),(459,mw254),(460,17937575197080),(461,mw253),(462,mw259),(464,774235803855360),(465,mw254),(466,mw253),(467,mw254),(470,mw265),(472,mw255),(473,233605630473600),(475,30869315455440),(477,213582290718720),(479,mw259)]
private def b14wq : List (ℤ × Form) := [(19467135872800,RowTable.r448.form),(447187921192320,RowTable.r451.form),(36153252335200,RowTable.r452.form),(747538017515520,RowTable.r454.form),(mw254,RowTable.r459.form),(17937575197080,RowTable.r460.form),(mw253,RowTable.r461.form),(mw259,RowTable.r462.form),(774235803855360,RowTable.r464.form),(mw254,RowTable.r465.form),(mw253,RowTable.r466.form),(mw254,RowTable.r467.form),(mw265,RowTable.r470.form),(mw255,RowTable.r472.form),(233605630473600,RowTable.r473.form),(30869315455440,RowTable.r475.form),(213582290718720,RowTable.r477.form),(mw259,RowTable.r479.form)]
private theorem b14w_scan_active6_0 : scanOk active6_0 rows.toList 0 b14w b14wq = true := by decide +kernel
private theorem b14w_valid_active6_0 : valid rows active6_0 b14w = true := (scan_valid_pairs rows active6_0 b14w b14wq b14w_scan_active6_0).1
private theorem b14wq_eq : pairs rows b14w = b14wq := (scan_valid_pairs rows active6_0 b14w b14wq b14w_scan_active6_0).2
private def b15w : Weights := [(482,mw253),(484,mw29),(486,mw14),(487,mw255),(488,mw212),(491,mw266),(492,mw29),(493,mw259),(495,mw267),(498,mw266),(499,5453827948800),(500,23633254444800),(501,mw268),(502,mw267),(504,mw266),(508,mw269),(509,mw85),(511,12514587346800)]
private def b15wq : List (ℤ × Form) := [(mw253,RowTable.r482.form),(mw29,RowTable.r4457.form),(mw14,RowTable.r486.form),(mw255,RowTable.r487.form),(mw212,RowTable.r488.form),(mw266,RowTable.r491.form),(mw29,RowTable.r492.form),(mw259,RowTable.r493.form),(mw267,RowTable.r495.form),(mw266,RowTable.r498.form),(5453827948800,RowTable.r499.form),(23633254444800,RowTable.r500.form),(mw268,RowTable.r4460.form),(mw267,RowTable.r502.form),(mw266,RowTable.r504.form),(mw269,RowTable.r508.form),(mw85,RowTable.r509.form),(12514587346800,RowTable.r511.form)]
private theorem b15w_scan_active6_0 : scanOk active6_0 rows.toList 0 b15w b15wq = true := by decide +kernel
private theorem b15w_valid_active6_0 : valid rows active6_0 b15w = true := (scan_valid_pairs rows active6_0 b15w b15wq b15w_scan_active6_0).1
private theorem b15wq_eq : pairs rows b15w = b15wq := (scan_valid_pairs rows active6_0 b15w b15wq b15w_scan_active6_0).2
private def b16w : Weights := [(513,mw270),(515,mw271),(516,mw272),(519,27532092162960),(520,150175048161600),(522,mw265),(523,mw265),(528,8968787598540),(529,73210335978780),(530,174369917032080),(531,-5214411394500),(533,mw270),(535,mw271),(536,mw272),(538,mw268),(539,233605630473600),(540,13348893169920),(543,-30035009632320)]
private def b16wq : List (ℤ × Form) := [(mw270,RowTable.r513.form),(mw271,RowTable.r515.form),(mw272,RowTable.r516.form),(27532092162960,RowTable.r4463.form),(150175048161600,RowTable.r520.form),(mw265,RowTable.r522.form),(mw265,RowTable.r523.form),(8968787598540,RowTable.r528.form),(73210335978780,RowTable.r529.form),(174369917032080,RowTable.r530.form),(-5214411394500,RowTable.r531.form),(mw270,RowTable.r533.form),(mw271,RowTable.r535.form),(mw272,RowTable.r536.form),(mw268,RowTable.r4466.form),(233605630473600,RowTable.r539.form),(13348893169920,RowTable.r540.form),(-30035009632320,RowTable.r543.form)]
private theorem b16w_scan_active6_0 : scanOk active6_0 rows.toList 0 b16w b16wq = true := by decide +kernel
private theorem b16w_valid_active6_0 : valid rows active6_0 b16w = true := (scan_valid_pairs rows active6_0 b16w b16wq b16w_scan_active6_0).1
private theorem b16wq_eq : pairs rows b16w = b16wq := (scan_valid_pairs rows active6_0 b16w b16wq b16w_scan_active6_0).2
private def b17w : Weights := [(544,mw268),(545,mw259),(549,83430582312000),(552,mw269),(554,44635361536920),(556,34623691659480),(558,mw262),(559,mw191),(563,mw29),(565,mw262),(567,mw265),(570,mw263),(571,9058177508160),(574,81046851388800)]
private def b17wq : List (ℤ × Form) := [(mw268,RowTable.r4467.form),(mw259,RowTable.r545.form),(83430582312000,RowTable.r549.form),(mw269,RowTable.r552.form),(44635361536920,RowTable.r554.form),(34623691659480,RowTable.r556.form),(mw262,RowTable.r4469.form),(mw191,RowTable.r559.form),(mw29,RowTable.r563.form),(mw262,RowTable.r4470.form),(mw265,RowTable.r567.form),(mw263,RowTable.r570.form),(9058177508160,RowTable.r4471.form),(81046851388800,RowTable.r574.form)]
private theorem b17w_scan_active6_0 : scanOk active6_0 rows.toList 0 b17w b17wq = true := by decide +kernel
private theorem b17w_valid_active6_0 : valid rows active6_0 b17w = true := (scan_valid_pairs rows active6_0 b17w b17wq b17w_scan_active6_0).1
private theorem b17wq_eq : pairs rows b17w = b17wq := (scan_valid_pairs rows active6_0 b17w b17wq b17w_scan_active6_0).2
private def b18w : Weights := [(576,35755963848000),(577,mw262),(578,mw267),(580,mw265),(582,mw29),(583,mw264),(586,70394553825750),(587,-148089283603800),(588,9385940510100),(589,mw186),(590,mw264),(593,79780494335850),(594,-148089283603800),(596,782161709175),(598,152399863689920),(599,23916766929440),(602,40602883391840),(604,mw29),(606,mw255),(607,mw14)]
private def b18wq : List (ℤ × Form) := [(35755963848000,RowTable.r576.form),(mw262,RowTable.r4472.form),(mw267,RowTable.r578.form),(mw265,RowTable.r580.form),(mw29,RowTable.r582.form),(mw264,RowTable.r4473.form),(70394553825750,RowTable.r586.form),(-148089283603800,RowTable.r587.form),(9385940510100,RowTable.r588.form),(mw186,RowTable.r589.form),(mw264,RowTable.r4474.form),(79780494335850,RowTable.r593.form),(-148089283603800,RowTable.r594.form),(782161709175,RowTable.r596.form),(152399863689920,RowTable.r598.form),(23916766929440,RowTable.r599.form),(40602883391840,RowTable.r602.form),(mw29,RowTable.r4476.form),(mw255,RowTable.r606.form),(mw14,RowTable.r607.form)]
private theorem b18w_scan_active6_0 : scanOk active6_0 rows.toList 0 b18w b18wq = true := by decide +kernel
private theorem b18w_valid_active6_0 : valid rows active6_0 b18w = true := (scan_valid_pairs rows active6_0 b18w b18wq b18w_scan_active6_0).1
private theorem b18wq_eq : pairs rows b18w = b18wq := (scan_valid_pairs rows active6_0 b18w b18wq b18w_scan_active6_0).2
private def b19w : Weights := [(608,-186884504378880),(611,mw29),(613,mw255),(614,mw14),(615,-186884504378880),(618,33094130983760),(619,177985242265600),(620,mw119),(624,27810194104000),(626,mw261),(627,mw265),(629,mw267),(631,mw266),(635,mw269),(636,mw85),(638,12514587346800)]
private def b19wq : List (ℤ × Form) := [(-186884504378880,RowTable.r608.form),(mw29,RowTable.r4477.form),(mw255,RowTable.r613.form),(mw14,RowTable.r614.form),(-186884504378880,RowTable.r615.form),(33094130983760,RowTable.r4478.form),(177985242265600,RowTable.r619.form),(mw119,RowTable.r620.form),(27810194104000,RowTable.r624.form),(mw261,RowTable.r626.form),(mw265,RowTable.r627.form),(mw267,RowTable.r629.form),(mw266,RowTable.r631.form),(mw269,RowTable.r635.form),(mw85,RowTable.r636.form),(12514587346800,RowTable.r638.form)]
private theorem b19w_scan_active6_0 : scanOk active6_0 rows.toList 0 b19w b19wq = true := by decide +kernel
private theorem b19w_valid_active6_0 : valid rows active6_0 b19w = true := (scan_valid_pairs rows active6_0 b19w b19wq b19w_scan_active6_0).1
private theorem b19wq_eq : pairs rows b19w = b19wq := (scan_valid_pairs rows active6_0 b19w b19wq b19w_scan_active6_0).2
private def b20w : Weights := [(642,82179123577320),(643,mw272),(647,96779475481920),(649,mw253),(650,mw265),(655,8968787598540),(656,73210335978780),(657,174369917032080),(658,-5214411394500),(662,82179123577320),(663,mw272),(666,113465591944320),(668,mw253),(670,-16686116462400),(671,14183198993040)]
private def b20wq : List (ℤ × Form) := [(82179123577320,RowTable.r642.form),(mw272,RowTable.r643.form),(96779475481920,RowTable.r647.form),(mw253,RowTable.r649.form),(mw265,RowTable.r650.form),(8968787598540,RowTable.r655.form),(73210335978780,RowTable.r656.form),(174369917032080,RowTable.r657.form),(-5214411394500,RowTable.r658.form),(82179123577320,RowTable.r662.form),(mw272,RowTable.r663.form),(113465591944320,RowTable.r666.form),(mw253,RowTable.r668.form),(-16686116462400,RowTable.r670.form),(14183198993040,RowTable.r4486.form)]
private theorem b20w_scan_active6_0 : scanOk active6_0 rows.toList 0 b20w b20wq = true := by decide +kernel
private theorem b20w_valid_active6_0 : valid rows active6_0 b20w = true := (scan_valid_pairs rows active6_0 b20w b20wq b20w_scan_active6_0).1
private theorem b20wq_eq : pairs rows b20w = b20wq := (scan_valid_pairs rows active6_0 b20w b20wq b20w_scan_active6_0).2
private def b21w : Weights := [(672,mw259),(676,83430582312000),(679,164358247154640),(683,34623691659480),(686,mw191),(690,mw29),(692,mw254),(694,mw265),(697,mw263),(699,159352412215920),(701,2502917469360),(703,34623691659480)]
private def b21wq : List (ℤ × Form) := [(mw259,RowTable.r672.form),(83430582312000,RowTable.r676.form),(164358247154640,RowTable.r679.form),(34623691659480,RowTable.r683.form),(mw191,RowTable.r686.form),(mw29,RowTable.r690.form),(mw254,RowTable.r4489.form),(mw265,RowTable.r694.form),(mw263,RowTable.r697.form),(159352412215920,RowTable.r699.form),(2502917469360,RowTable.r701.form),(34623691659480,RowTable.r703.form)]
private theorem b21w_scan_active6_0 : scanOk active6_0 rows.toList 0 b21w b21wq = true := by decide +kernel
private theorem b21w_valid_active6_0 : valid rows active6_0 b21w = true := (scan_valid_pairs rows active6_0 b21w b21wq b21w_scan_active6_0).1
private theorem b21wq_eq : pairs rows b21w = b21wq := (scan_valid_pairs rows active6_0 b21w b21wq b21w_scan_active6_0).2
private def b22w : Weights := [(704,mw255),(705,mw267),(707,mw265),(709,mw29),(711,mw260),(713,41715291156000),(714,-138494766637920),(715,14183198993040),(716,15017504816160),(717,6674446584960),(718,mw260),(720,55064184325920),(721,-141831989930400),(723,mw255),(725,173535611208960),(729,30035009632320),(731,8429069140800),(733,10355713515840),(734,69049558226880),(735,-184132155271680)]
private def b22wq : List (ℤ × Form) := [(mw255,RowTable.r4491.form),(mw267,RowTable.r705.form),(mw265,RowTable.r707.form),(mw29,RowTable.r709.form),(mw260,RowTable.r711.form),(41715291156000,RowTable.r713.form),(-138494766637920,RowTable.r714.form),(14183198993040,RowTable.r715.form),(15017504816160,RowTable.r716.form),(6674446584960,RowTable.r4493.form),(mw260,RowTable.r718.form),(55064184325920,RowTable.r720.form),(-141831989930400,RowTable.r721.form),(mw255,RowTable.r723.form),(173535611208960,RowTable.r725.form),(30035009632320,RowTable.r729.form),(8429069140800,RowTable.r4495.form),(10355713515840,RowTable.r733.form),(69049558226880,RowTable.r734.form),(-184132155271680,RowTable.r735.form)]
private theorem b22w_scan_active6_0 : scanOk active6_0 rows.toList 0 b22w b22wq = true := by decide +kernel
private theorem b22w_valid_active6_0 : valid rows active6_0 b22w = true := (scan_valid_pairs rows active6_0 b22w b22wq b22w_scan_active6_0).1
private theorem b22wq_eq : pairs rows b22w = b22wq := (scan_valid_pairs rows active6_0 b22w b22wq b22w_scan_active6_0).2
private def b23w : Weights := [(737,1720218192000),(738,mw29),(741,80093359019520),(742,-146837824869120),(746,164636349095680),(747,7786854349120),(748,mw255),(751,24472970811520),(753,22450411240320),(754,9101518070400),(755,6674446584960),(756,mw267),(758,mw266),(762,mw269),(763,mw85),(765,12514587346800),(767,mw270)]
private def b23wq : List (ℤ × Form) := [(1720218192000,RowTable.r737.form),(mw29,RowTable.r4496.form),(80093359019520,RowTable.r741.form),(-146837824869120,RowTable.r742.form),(164636349095680,RowTable.r746.form),(7786854349120,RowTable.r747.form),(mw255,RowTable.r748.form),(24472970811520,RowTable.r751.form),(22450411240320,RowTable.r753.form),(9101518070400,RowTable.r754.form),(6674446584960,RowTable.r4498.form),(mw267,RowTable.r756.form),(mw266,RowTable.r758.form),(mw269,RowTable.r762.form),(mw85,RowTable.r763.form),(12514587346800,RowTable.r765.form),(mw270,RowTable.r767.form)]
private theorem b23w_scan_active6_0 : scanOk active6_0 rows.toList 0 b23w b23wq = true := by decide +kernel
private theorem b23w_valid_active6_0 : valid rows active6_0 b23w = true := (scan_valid_pairs rows active6_0 b23w b23wq b23w_scan_active6_0).1
private theorem b23wq_eq : pairs rows b23w = b23wq := (scan_valid_pairs rows active6_0 b23w b23wq b23w_scan_active6_0).2
private def b24w : Weights := [(769,mw271),(770,mw272),(773,10845975700560),(774,150175048161600),(776,mw265),(777,mw265),(782,8968787598540),(783,73210335978780),(784,174369917032080),(785,-5214411394500),(787,mw270),(789,mw271),(790,mw272),(792,9455465995360),(793,233605630473600),(794,mw119),(797,-27810194104000),(798,mw268),(799,mw259)]
private def b24wq : List (ℤ × Form) := [(mw271,RowTable.r769.form),(mw272,RowTable.r770.form),(10845975700560,RowTable.r4501.form),(150175048161600,RowTable.r774.form),(mw265,RowTable.r776.form),(mw265,RowTable.r777.form),(8968787598540,RowTable.r782.form),(73210335978780,RowTable.r783.form),(174369917032080,RowTable.r784.form),(-5214411394500,RowTable.r785.form),(mw270,RowTable.r787.form),(mw271,RowTable.r789.form),(mw272,RowTable.r790.form),(9455465995360,RowTable.r4504.form),(233605630473600,RowTable.r793.form),(mw119,RowTable.r794.form),(-27810194104000,RowTable.r797.form),(mw268,RowTable.r4505.form),(mw259,RowTable.r799.form)]
private theorem b24w_scan_active6_0 : scanOk active6_0 rows.toList 0 b24w b24wq = true := by decide +kernel
private theorem b24w_valid_active6_0 : valid rows active6_0 b24w = true := (scan_valid_pairs rows active6_0 b24w b24wq b24w_scan_active6_0).1
private theorem b24wq_eq : pairs rows b24w = b24wq := (scan_valid_pairs rows active6_0 b24w b24wq b24w_scan_active6_0).2
private def b25w : Weights := [(803,83430582312000),(805,mw29),(806,160186718039040),(810,36709456217280),(812,mw268),(813,mw191),(817,mw29),(819,mw268),(821,mw265),(824,mw263),(825,mw29),(826,146837824869120),(828,6674446584960),(830,36709456217280),(831,mw268)]
private def b25wq : List (ℤ × Form) := [(83430582312000,RowTable.r803.form),(mw29,RowTable.r4506.form),(160186718039040,RowTable.r806.form),(36709456217280,RowTable.r810.form),(mw268,RowTable.r4507.form),(mw191,RowTable.r813.form),(mw29,RowTable.r817.form),(mw268,RowTable.r4508.form),(mw265,RowTable.r821.form),(mw263,RowTable.r824.form),(mw29,RowTable.r4509.form),(146837824869120,RowTable.r826.form),(6674446584960,RowTable.r828.form),(36709456217280,RowTable.r830.form),(mw268,RowTable.r4510.form)]
private theorem b25w_scan_active6_0 : scanOk active6_0 rows.toList 0 b25w b25wq = true := by decide +kernel
private theorem b25w_valid_active6_0 : valid rows active6_0 b25w = true := (scan_valid_pairs rows active6_0 b25w b25wq b25w_scan_active6_0).1
private theorem b25wq_eq : pairs rows b25w = b25wq := (scan_valid_pairs rows active6_0 b25w b25wq b25w_scan_active6_0).2
private def b26w : Weights := [(832,mw267),(834,mw265),(836,mw29),(837,2502917469360),(840,68308789267950),(841,-139746225372600),(842,13557469625700),(843,2346485127525),(844,mw29),(847,80093359019520),(848,-146837824869120),(851,mw264),(852,mw191),(856,mw29),(860,10706924730040),(861,67995924584280),(862,-181322465558080)]
private def b26wq : List (ℤ × Form) := [(mw267,RowTable.r832.form),(mw265,RowTable.r834.form),(mw29,RowTable.r836.form),(2502917469360,RowTable.r4511.form),(68308789267950,RowTable.r840.form),(-139746225372600,RowTable.r841.form),(13557469625700,RowTable.r842.form),(2346485127525,RowTable.r843.form),(mw29,RowTable.r4512.form),(80093359019520,RowTable.r847.form),(-146837824869120,RowTable.r848.form),(mw264,RowTable.r4513.form),(mw191,RowTable.r852.form),(mw29,RowTable.r856.form),(10706924730040,RowTable.r860.form),(67995924584280,RowTable.r861.form),(-181322465558080,RowTable.r862.form)]
private theorem b26w_scan_active6_0 : scanOk active6_0 rows.toList 0 b26w b26wq = true := by decide +kernel
private theorem b26w_valid_active6_0 : valid rows active6_0 b26w = true := (scan_valid_pairs rows active6_0 b26w b26wq b26w_scan_active6_0).1
private theorem b26wq_eq : pairs rows b26w = b26wq := (scan_valid_pairs rows active6_0 b26w b26wq b26w_scan_active6_0).2
private def b27w : Weights := [(864,3476274263000),(865,mw29),(868,80093359019520),(869,-146837824869120),(872,16408014521360),(873,177985242265600),(874,mw119),(878,27810194104000),(880,mw261),(881,mw265),(882,246954523643520),(883,113465591944320),(885,mw265),(886,30035009632320),(887,mw254),(889,mw259),(890,-173535611208960),(894,-276989533275840),(895,mw255)]
private def b27wq : List (ℤ × Form) := [(3476274263000,RowTable.r864.form),(mw29,RowTable.r4515.form),(80093359019520,RowTable.r868.form),(-146837824869120,RowTable.r869.form),(16408014521360,RowTable.r4516.form),(177985242265600,RowTable.r873.form),(mw119,RowTable.r874.form),(27810194104000,RowTable.r878.form),(mw261,RowTable.r880.form),(mw265,RowTable.r881.form),(246954523643520,RowTable.r882.form),(113465591944320,RowTable.r883.form),(mw265,RowTable.r885.form),(30035009632320,RowTable.r886.form),(mw254,RowTable.r887.form),(mw259,RowTable.r889.form),(-173535611208960,RowTable.r890.form),(-276989533275840,RowTable.r894.form),(mw255,RowTable.r895.form)]
private theorem b27w_scan_active6_0 : scanOk active6_0 rows.toList 0 b27w b27wq = true := by decide +kernel
private theorem b27w_valid_active6_0 : valid rows active6_0 b27w = true := (scan_valid_pairs rows active6_0 b27w b27wq b27w_scan_active6_0).1
private theorem b27wq_eq : pairs rows b27w = b27wq := (scan_valid_pairs rows active6_0 b27w b27wq b27w_scan_active6_0).2
private def b28w : Weights := [(896,-467211260947200),(897,mw265),(902,199628237897088),(906,100671981280640),(908,7981571776640),(912,185012268672)]
private def b28wq : List (ℤ × Form) := [(-467211260947200,RowTable.r896.form),(mw265,RowTable.r4517.form),(199628237897088,RowTable.r902.form),(100671981280640,RowTable.r906.form),(7981571776640,RowTable.r908.form),(185012268672,RowTable.r912.form)]
private theorem b28w_scan_active6_0 : scanOk active6_0 rows.toList 0 b28w b28wq = true := by decide +kernel
private theorem b28w_valid_active6_0 : valid rows active6_0 b28w = true := (scan_valid_pairs rows active6_0 b28w b28wq b28w_scan_active6_0).1
private theorem b28wq_eq : pairs rows b28w = b28wq := (scan_valid_pairs rows active6_0 b28w b28wq b28w_scan_active6_0).2
private def b29w : Weights := [(1025,93442252189440),(1038,mw268),(1041,-46721126094720)]
private def b29wq : List (ℤ × Form) := [(93442252189440,RowTable.r1025.form),(mw268,RowTable.r1038.form),(-46721126094720,RowTable.r1041.form)]
private theorem b29w_scan_active6_0 : scanOk active6_0 rows.toList 0 b29w b29wq = true := by decide +kernel
private theorem b29w_valid_active6_0 : valid rows active6_0 b29w = true := (scan_valid_pairs rows active6_0 b29w b29wq b29w_scan_active6_0).1
private theorem b29wq_eq : pairs rows b29w = b29wq := (scan_valid_pairs rows active6_0 b29w b29wq b29w_scan_active6_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_0 (b0w ++ (b1w ++ (b2w ++ (b3w ++ (b4w ++ (b5w ++ (b6w ++ (b7w ++ (b8w ++ (b9w ++ (b10w ++ (b11w ++ (b12w ++ (b13w ++ (b14w ++ (b15w ++ (b16w ++ (b17w ++ (b18w ++ (b19w ++ (b20w ++ (b21w ++ (b22w ++ (b23w ++ (b24w ++ (b25w ++ (b26w ++ (b27w ++ (b28w ++ (b29w))))))))))))))))))))))))))))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq ++ (b4wq ++ (b5wq ++ (b6wq ++ (b7wq ++ (b8wq ++ (b9wq ++ (b10wq ++ (b11wq ++ (b12wq ++ (b13wq ++ (b14wq ++ (b15wq ++ (b16wq ++ (b17wq ++ (b18wq ++ (b19wq ++ (b20wq ++ (b21wq ++ (b22wq ++ (b23wq ++ (b24wq ++ (b25wq ++ (b26wq ++ (b27wq ++ (b28wq ++ (b29wq))))))))))))))))))))))))))))))
    648700096269456000 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active6_0, b1w_valid_active6_0, b2w_valid_active6_0, b3w_valid_active6_0, b4w_valid_active6_0, b5w_valid_active6_0, b6w_valid_active6_0, b7w_valid_active6_0, b8w_valid_active6_0, b9w_valid_active6_0, b10w_valid_active6_0, b11w_valid_active6_0, b12w_valid_active6_0, b13w_valid_active6_0, b14w_valid_active6_0, b15w_valid_active6_0, b16w_valid_active6_0, b17w_valid_active6_0, b18w_valid_active6_0, b19w_valid_active6_0, b20w_valid_active6_0, b21w_valid_active6_0, b22w_valid_active6_0, b23w_valid_active6_0, b24w_valid_active6_0, b25w_valid_active6_0, b26w_valid_active6_0, b27w_valid_active6_0, b28w_valid_active6_0, b29w_valid_active6_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq, b4wq_eq, b5wq_eq, b6wq_eq, b7wq_eq, b8wq_eq, b9wq_eq, b10wq_eq, b11wq_eq, b12wq_eq, b13wq_eq, b14wq_eq, b15wq_eq, b16wq_eq, b17wq_eq, b18wq_eq, b19wq_eq, b20wq_eq, b21wq_eq, b22wq_eq, b23wq_eq, b24wq_eq, b25wq_eq, b26wq_eq, b27wq_eq, b28wq_eq, b29wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case6_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case6_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_1 i = true → Holds x i
private def b27w : Weights := [(864,mw235),(865,mw145),(868,mw218),(869,mw219),(872,mw225),(873,mw163),(880,mw191),(881,mw192),(882,mw236),(883,mw237),(885,mw91),(886,mw48),(887,mw4),(889,mw38),(890,mw238),(894,mw239),(895,mw14)]
private def b27wq : List (ℤ × Form) := [(mw235,RowTable.r864.form),(mw145,RowTable.r4515.form),(mw218,RowTable.r868.form),(mw219,RowTable.r869.form),(mw225,RowTable.r4516.form),(mw163,RowTable.r873.form),(mw191,RowTable.r880.form),(mw192,RowTable.r881.form),(mw236,RowTable.r882.form),(mw237,RowTable.r883.form),(mw91,RowTable.r885.form),(mw48,RowTable.r886.form),(mw4,RowTable.r887.form),(mw38,RowTable.r889.form),(mw238,RowTable.r890.form),(mw239,RowTable.r894.form),(mw14,RowTable.r895.form)]
private theorem b27w_scan_active6_1 : scanOk active6_1 rows.toList 0 b27w b27wq = true := by decide +kernel
private theorem b27w_valid_active6_1 : valid rows active6_1 b27w = true := (scan_valid_pairs rows active6_1 b27w b27wq b27w_scan_active6_1).1
private theorem b27wq_eq : pairs rows b27w = b27wq := (scan_valid_pairs rows active6_1 b27w b27wq b27w_scan_active6_1).2
private def b29w : Weights := [(1025,mw193),(1027,mw165),(1038,mw173),(1041,mw250)]
private def b29wq : List (ℤ × Form) := [(mw193,RowTable.r1025.form),(mw165,RowTable.r1027.form),(mw173,RowTable.r1038.form),(mw250,RowTable.r1041.form)]
private theorem b29w_scan_active6_1 : scanOk active6_1 rows.toList 0 b29w b29wq = true := by decide +kernel
private theorem b29w_valid_active6_1 : valid rows active6_1 b29w = true := (scan_valid_pairs rows active6_1 b29w b29wq b29w_scan_active6_1).1
private theorem b29wq_eq : pairs rows b29w = b29wq := (scan_valid_pairs rows active6_1 b29w b29wq b29w_scan_active6_1).2
private theorem mono : ∀ i, common i = true → active6_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_1 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb39 ++ (wb53 ++ (wb41 ++ (wb7 ++ (wb8 ++ (wb56 ++ (wb9 ++ (wb50 ++ (wb33 ++ (wb51 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb57 ++ (wb58 ++ (wb37 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (b27w ++ (wb25 ++ (b29w))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb39q ++ (wb53q ++ (wb41q ++ (wb7q ++ (wb8q ++ (wb56q ++ (wb9q ++ (wb50q ++ (wb33q ++ (wb51q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb57q ++ (wb58q ++ (wb37q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (b27wq ++ (wb25q ++ (b29wq))))))))))))))))))))))))))))))
    22708566493150728960 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb53 wb53_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb56 wb56_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb50 wb50_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb51 wb51_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb57 wb57_valid_common, valid_mono rows mono wb58 wb58_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, b27w_valid_active6_1, valid_mono rows mono wb25 wb25_valid_common, b29w_valid_active6_1⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb39q_eq, wb53q_eq, wb41q_eq, wb7q_eq, wb8q_eq, wb56q_eq, wb9q_eq, wb50q_eq, wb33q_eq, wb51q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb57q_eq, wb58q_eq, wb37q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, b27wq_eq, wb25q_eq, b29wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case6_1

end Merged_BetaKernel_j2_P3_6_0

-- merged module BetaKernel_j2_P3_all
section Merged_BetaKernel_j2_P3_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3
theorem infeasible (branch : Fin 14) (x : ℕ → ℚ) (hx : x 0 = 1) (h : Satisfies branch x) : False := by
  fin_cases branch
  · exact case0_0.infeasible x hx h
  · exact case0_1.infeasible x hx h
  · exact case1_0.infeasible x hx h
  · exact case1_1.infeasible x hx h
  · exact case2_0.infeasible x hx h
  · exact case2_1.infeasible x hx h
  · exact case3_0.infeasible x hx h
  · exact case3_1.infeasible x hx h
  · exact case4_0.infeasible x hx h
  · exact case4_1.infeasible x hx h
  · exact case5_0.infeasible x hx h
  · exact case5_1.infeasible x hx h
  · exact case6_0.infeasible x hx h
  · exact case6_1.infeasible x hx h
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3

end Merged_BetaKernel_j2_P3_all
